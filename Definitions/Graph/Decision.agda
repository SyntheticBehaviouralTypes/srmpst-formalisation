{-# OPTIONS --guardedness #-}

open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_; lose)
import Data.List.Relation.Unary.All as All
open All using (All)
import Data.List.Relation.Unary.AllPairs as Pairs
open Pairs using (AllPairs)
import Data.List.Relation.Unary.Any as Any
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable using (map′)

module Definitions.Graph.Decision (N : ℕ) where

  open import Definitions.Actions N
  open import Definitions.Behav using (WellBehaved; Synchronous)
  open import Definitions.Graph.Bisimulation N
  open import Definitions.Graph.Core N
  open import Definitions.Graph.WellBehaved N

  allPairs/tabulate :
    ∀ {A : Set}
      {_R_ : A → A → Set}
      {xs : List A}
    → (∀ {x y} → x ∈ xs → y ∈ xs → x R y)
    → AllPairs _R_ xs
  allPairs/tabulate {xs = []} related =
    Pairs.[]
  allPairs/tabulate {xs = x ∷ xs} related =
    All.tabulate
      (λ y∈ → related (Any.here refl) (Any.there y∈))
      Pairs.∷
    allPairs/tabulate
      (λ x∈ y∈ → related (Any.there x∈) (Any.there y∈))

  listed⇒available :
    ∀ {n α t}
      {xs : List (Edge n)}
    → (α , t) ∈ xs
    → Available α xs
  listed⇒available member = lose member refl

  determinism/complete :
    ∀ {G}
    → BisimulationCorrect G
    → WellBehaved (graphTheory G)
    → ∀ s → AllPairs (SameTarget G) (edges G s)
  determinism/complete {G} correct well-behaved s =
    allPairs/tabulate determinism-pair
    where
      determinism-pair :
        ∀ {α α′ t t′}
        → (α , t) ∈ edges G s
        → (α′ , t′) ∈ edges G s
        → SameTarget G (α , t) (α′ , t′)
      determinism-pair left right refl =
        Equivalence.from correct
          (WellBehaved.determinism well-behaved
            (listed⇒step left)
            (listed⇒step right))

  -- Every pair of steps out of `s` satisfies `R` (both ways round), given
  -- that every pair of STEPS does.
  pairs/complete :
    ∀ {G}{R : Edge (size G) → Edge (size G) → Set} s
    → (∀ {α α′ t t′} → _-<_>->_ {G} s α t → _-<_>->_ {G} s α′ t′
       → R (α , t) (α′ , t′))
    → AllPairs (Both R) (edges G s)
  pairs/complete {G} s r =
    allPairs/tabulate λ left right →
      r (listed⇒step left) (listed⇒step right)
      , r (listed⇒step right) (listed⇒step left)

  choice/complete :
    ∀ {G}
    → WellBehaved (graphTheory G)
    → ∀ s → AllPairs (Both RecvCoherent) (edges G s)
  choice/complete {G} well-behaved s =
    pairs/complete {G = G} s λ gr gr′ Q rQ inc →
      WellBehaved.choice well-behaved {Q = Q} gr gr′ rQ inc

  labels/complete :
    ∀ {G}
    → WellBehaved (graphTheory G)
    → ∀ s → All (LabelsAfter G s) (edges G s)
  labels/complete {G} well-behaved s =
    All.tabulate labels-edge
    where
      labels-source :
        ∀ {β t γ γ′ u v}
        → (β , t) ∈ edges G s
        → (γ′ , v) ∈ edges G t
        → β ⋄ᵇ γ′
        → (γ , u) ∈ edges G s
        → comm γ′ ≡ comm γ
        → Available γ′ (edges G s)
      labels-source β∈ target∈ idle source∈ ceq =
        let _ , grⱼ =
              WellBehaved.labels well-behaved
                (listed⇒step β∈)
                (listed⇒step target∈)
                idle
                (listed⇒step source∈)
                ceq
        in listed⇒available (step⇒listed grⱼ)

      labels-target :
        ∀ {β t γ′ v}
        → (β , t) ∈ edges G s
        → (γ′ , v) ∈ edges G t
        → β ⋄ᵇ γ′
        → All
            (λ where
              (α , _) →
                comm γ′ ≡ comm α
                  → Available γ′ (edges G s))
            (edges G s)
      labels-target β∈ target∈ idle =
        All.tabulate
          (labels-source β∈ target∈ idle)

      labels-edge :
        ∀ {β t}
        → (β , t) ∈ edges G s
        → LabelsAfter G s (β , t)
      labels-edge β∈ =
        All.tabulate (labels-target β∈)

  diamond/complete :
    ∀ {G}
    → BisimulationCorrect G
    → WellBehaved (graphTheory G)
    → ∀ s → AllPairs (Both (Commutes G)) (edges G s)
  diamond/complete {G} correct well-behaved s =
    pairs/complete {G = G} s λ grα grβ independent →
      let _ , _ , grv , grw , vw =
            WellBehaved.diamond well-behaved grα grβ independent
      in completion/complete grv grw (Equivalence.from correct vw)

  localConditions/complete :
    ∀ {G}
    → BisimulationCorrect G
    → WellBehaved (graphTheory G)
    → LocalConditions G
  localConditions/complete {G} correct well-behaved =
    record
      { determinism = determinism/complete {G = G} correct well-behaved
      ; choice = choice/complete {G = G} well-behaved
      ; labels = labels/complete {G = G} well-behaved
      ; diamond = diamond/complete {G = G} correct well-behaved
      }

  -- `map′`, not `with`: a `with` forces the sub-decisions' proofs even when
  -- only `⌊_⌋` is inspected.
  wellBehavedWith? :
    (G : Graph)
    → BisimulationCorrect G
    → Dec (WellBehaved (graphTheory G))
  wellBehavedWith? G correct =
    map′
      (wellBehaved G correct)
      (localConditions/complete correct)
      (localConditions? G)

  wellBehaved? :
    (G : Graph) → Dec (WellBehaved (graphTheory G))
  wellBehaved? G =
    wellBehavedWith? G (bisimulationCorrect G)

  -- ══════════════════════════════════════════════════════════════════
  --  The synchronous instance
  -- ══════════════════════════════════════════════════════════════════

  balanced/complete :
    ∀ {G}
    → Synchronous (graphTheory G)
    → ∀ s → All BalancedEdge (edges G s)
  balanced/complete {G} sync s =
    All.tabulate λ member →
      Synchronous.balanced sync (listed⇒step member)

  communications/complete :
    ∀ {G}
    → Synchronous (graphTheory G)
    → ∀ s → All (CommunicationsAfter G s) (edges G s)
  communications/complete {G} sync s =
    All.tabulate no-new-edge
    where
      no-new-target :
        ∀ {β t γ u}
        → (β , t) ∈ edges G s
        → (γ , u) ∈ edges G t
        → β ∥ᵇ γ
        → Available γ (edges G s)
      no-new-target β∈ γ∈ idle =
        let _ , grγ =
              Synchronous.communications sync
                (listed⇒step β∈)
                (listed⇒step γ∈)
                idle
        in listed⇒available (step⇒listed grγ)

      no-new-edge :
        ∀ {β t}
        → (β , t) ∈ edges G s
        → CommunicationsAfter G s (β , t)
      no-new-edge β∈ =
        All.tabulate (no-new-target β∈)

  syncConditions/complete :
    ∀ {G}
    → Synchronous (graphTheory G)
    → SyncConditions G
  syncConditions/complete {G} sync =
    record
      { balanced = balanced/complete {G = G} sync
      ; communications = communications/complete {G = G} sync
      }

  synchronous? :
    (G : Graph) → Dec (Synchronous (graphTheory G))
  synchronous? G =
    map′ (synchronous G) (syncConditions/complete {G = G}) (syncConditions? G)
