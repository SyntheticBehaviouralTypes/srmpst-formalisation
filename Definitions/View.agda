{-# OPTIONS --guardedness #-}

-- Views of a theory, with a block's internal steps hidden.  A view has the
-- theory's states and labels.
--
--   * Local view of block `Ps`: what a process owning `Ps` is typed against.
--   * Global view of an assignment: every block's internal steps hidden.
--
-- Hiding is lazy: an own step may follow any run of internal steps.

open import Data.Nat using (ℕ)
open import Data.List using (List)
import Data.Fin.Properties as FinP
open import Data.Fin.Subset using (_∈_)
open import Data.Fin.Subset.Properties using (_∈?_)
open import Data.Product using (∃-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
  using (Star)
open import Data.Vec using () renaming (lookup to lu)
open import Relation.Nullary using (¬_; Dec)
open import Relation.Nullary.Decidable using (_→?_)

open import Definitions.Behav using (BTheory; Balanced)

module Definitions.View {N : ℕ} (B : BTheory N) where

  open import Definitions.Common N
  open import Definitions.Actions N
  open import Definitions.Proc N using (Assignment)
  open BTheory B

  -- ══════════════════════════════════════════════════════════════════
  --  One block
  -- ══════════════════════════════════════════════════════════════════

  module Block (Ps : PartSet) where

    -- Every participant is a role of `Ps`: the process talks to itself.
    Internal : Action → Set
    Internal α = ∀ X → X ∈α α → X ∈ Ps

    internal? : ∀ α → Dec (Internal α)
    internal? α = FinP.all? λ X → (X ∈α? α) →? (X ∈? Ps)

  open Block public

  infix 4 _-[⊆_]->_

  -- G —⊆R→ G′: a step internal to `R`.
  _-[⊆_]->_ : Behav → PartSet → Behav → Set
  G -[⊆ R ]-> G′ = ∃[ γ ] G -< γ >-> G′ × Internal R γ

  -- ══════════════════════════════════════════════════════════════════
  --  The local view of a block
  -- ══════════════════════════════════════════════════════════════════

  module Local (Ps : PartSet) where

    infix 4 _-<_>->ᵛ_

    -- The paper's →V-Ext and →V-Own: an outsiders' step, or an own step
    -- after own internal steps.
    data _-<_>->ᵛ_ : Behav → Action → Behav → Set where

      V-Ext :
        ∀ {G α G′}
        → Ps ∉αˢ α
        → G -< α >-> G′
        → G -< α >->ᵛ G′

      V-Own :
        ∀ {G α G″ G′}
        → Ps ∈αˢ α
        → ¬ Internal Ps α
        → Star (_-[⊆ Ps ]->_) G G″
        → G″ -< α >-> G′
        → G -< α >->ᵛ G′

    infix 4 _∥ᵛ_

    -- Concurrent in `B`, and not both involving `Ps`: the roles of `Ps`
    -- are one process, whose own steps may enable each other.
    _∥ᵛ_ : Action → Action → Set
    α ∥ᵛ β = α ∥ β × ¬ (Ps ∈αˢ α × Ps ∈αˢ β)

    ∥⊆⋄ᵛ : ∀ {α β} → α ∥ᵛ β → α ⋄ β
    ∥⊆⋄ᵛ (c , _) = ∥⊆⋄ c

    -- Its independence is `B`'s.
    view : BTheory N
    view = record
      { Behav = Behav ; _-<_>->_ = _-<_>->ᵛ_ ; _∥_ = _∥ᵛ_
      ; _⋄_ = _⋄_ ; ∥⊆⋄ = ∥⊆⋄ᵛ }

    -- A view step is a step of `B` with the same label.
    balanced/view : Balanced B → Balanced view
    balanced/view bal = record
      { balanced = λ { (V-Ext _ gr)       → Balanced.balanced bal gr
                     ; (V-Own _ _ _ gr) → Balanced.balanced bal gr } }

  open Local public

  -- ══════════════════════════════════════════════════════════════════
  --  The global view of an assignment
  -- ══════════════════════════════════════════════════════════════════

  -- Not opened: every use has one assignment, `open Global Ρ`.

  module Global {K : ℕ} (Ρ : Assignment K) where

    open Assignment Ρ

    block : Part → PartSet
    block X = lu roles (owner X)

    -- Internal to the block of a participant of `α`: hidden before `α`.
    τ⟨_⟩ : Action → Behav → Behav → Set
    τ⟨ α ⟩ G G′ =
      ∃[ γ ] G -< γ >-> G′ × ∃[ X ] X ∈α α × Internal (block X) γ

    -- Internal to the block of one of its participants, hence to a block.
    Hidden : Action → Set
    Hidden α = ∃[ X ] X ∈α α × Internal (block X) α

    infix 4 _-<_>->ᵍ_

    _-<_>->ᵍ_ : Behav → Action → Behav → Set
    G -< α >->ᵍ G″ =
      ¬ Hidden α × ∃[ G₁ ] Star τ⟨ α ⟩ G G₁ × G₁ -< α >-> G″

    global : BTheory N
    global = record
      { Behav = Behav ; _-<_>->_ = _-<_>->ᵍ_ ; _∥_ = _∥_
      ; _⋄_ = _⋄_ ; ∥⊆⋄ = ∥⊆⋄ }

    -- Runs of the global view.
    infix 4 _-[_]->ᵍ_

    _-[_]->ᵍ_ : Behav → List Action → Behav → Set
    _-[_]->ᵍ_ = BTheory._-[_]->_ global
