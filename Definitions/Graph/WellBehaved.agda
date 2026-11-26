{-# OPTIONS --guardedness #-}

open import Data.Fin using (Fin)
import Data.Fin.Properties as Fin
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; [])
open import Data.List.Membership.Propositional using (_∈_; find; lose)
import Data.List.Relation.Unary.All as All
open All using (All)
import Data.List.Relation.Unary.AllPairs as Pairs
open Pairs using (AllPairs)
import Data.List.Relation.Unary.Any as Any
open import Data.Nat using (ℕ; suc)
import Data.Nat.Properties as Nat
open import Data.Product
  using (_×_; _,_; proj₁; proj₂; Σ-syntax)
open import Data.Fin.Subset using (_∉_; Nonempty)
open import Data.Fin.Subset.Properties using (_∈?_; nonempty?)
open import Data.Maybe using (just; nothing)
open import Data.Bool using (T)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no; ¬?)
open import Relation.Nullary.Decidable using (map′; T?; _×?_; _→?_)

open import Definitions.Behav using (BTheory; WellBehaved; Synchronous)

module Definitions.Graph.WellBehaved (N : ℕ) where

  open import Definitions.Common N using (PartSet)
  open import Definitions.Actions N
  open import Definitions.Graph.Action N
  open import Definitions.Graph.Core N
  open import Definitions.Graph.Bisimulation N

  private
    variable
      n : ℕ

  -- Decisions take bisimilarity as an argument, so one matrix is shared.
  BisimDec : Graph → Set
  BisimDec G = ∀ s t → Dec (Bisimilar G s t)

  -- Up to `~`, as `WellBehaved.determinism` is.
  SameTarget : (G : Graph) → Edge (size G) → Edge (size G) → Set
  SameTarget G (α , t) (α′ , t′) = α ≡ α′ → Bisimilar G t t′

  sameTarget? :
    ∀ {G} → BisimDec G
    → (left right : Edge (size G)) → Dec (SameTarget G left right)
  sameTarget? bisimT? (α , t) (α′ , t′) =
    (α ≟Action α′) →? bisimT? t t′

  -- `AllPairs` sees each pair once, so conditions use `Both R`.
  Both : {A : Set} → (A → A → Set) → A → A → Set
  Both R x y = R x y × R y x

  both? :
    ∀ {A : Set}{R : A → A → Set}
    → (∀ x y → Dec (R x y)) → ∀ x y → Dec (Both R x y)
  both? R? x y = R? x y ×? R? y x

  both/refl : ∀ {A : Set}{R : A → A → Set} → (∀ x → R x x) → ∀ x → Both R x x
  both/refl r x = r x , r x

  RecvCoherent : Edge n → Edge n → Set
  RecvCoherent (α , _) (α′ , _) =
    ∀ Q → Recv α Q → Q ∈α α′ → comm α ≡ comm α′

  recvCoherent? :
    (left right : Edge n) → Dec (RecvCoherent left right)
  recvCoherent? (α , _) (α′ , _) =
    Fin.all? λ Q →
      Recv? α Q →? (Q ∈α? α′) →? (comm α ≟Comm comm α′)

  recvCoherent/refl : ∀ {n} (edge : Edge n) → RecvCoherent edge edge
  recvCoherent/refl _ _ _ _ = refl

  Available : ∀ {n} → Action → List (Edge n) → Set
  Available α = Any.Any (λ edge → proj₁ edge ≡ α)

  available? :
    ∀ {n} (α : Action) (xs : List (Edge n)) → Dec (Available α xs)
  available? α =
    Any.any? λ where
      (β , _) → β ≟Action α

  available/target :
    ∀ {n α}
      {xs : List (Edge n)}
    → Available α xs
    → Σ[ t ∈ Fin n ] (α , t) ∈ xs
  available/target available with find available
  ... | (_ , t) , member , refl = t , member

  CommunicationsAfter :
    (G : Graph) → State G → Edge (size G) → Set
  CommunicationsAfter G s (β , t) =
    All
      (λ where
        (γ , _) →
          β ∥ᵇ γ
            → Available γ (edges G s))
      (edges G t)

  communicationsAfter? :
    (G : Graph) (s : State G) (edge : Edge (size G))
    → Dec (CommunicationsAfter G s edge)
  communicationsAfter? G s (β , t) =
    All.all?
      (λ where
        (γ , _) →
          (¬? (β ≟Action γ) ×? Fin.all? (λ X → (X ∈α? γ) →? (X ∉α? β)))
          →? available? γ (edges G s))
      (edges G t)

  LabelsAfter :
    (G : Graph) → State G → Edge (size G) → Set
  LabelsAfter G s (β , t) =
    All
      (λ where
        (α′ , _) →
          β ⋄ᵇ α′
            → All
                (λ where
                  (α , _) →
                    comm α′ ≡ comm α
                      → Available α′ (edges G s))
                (edges G s))
      (edges G t)

  labelsAfter? :
    (G : Graph) (s : State G) (edge : Edge (size G))
    → Dec (LabelsAfter G s edge)
  labelsAfter? G s (β , t) =
    All.all?
      (λ where
        (α′ , _) →
          (β ⋄ᵇ? α′) →?
            All.all?
              (λ where
                (α , _) →
                  (comm α′ ≟Comm comm α) →?
                    available? α′ (edges G s))
              (edges G s))
      (edges G t)

  -- Both closings exist and their targets are bisimilar.
  Completion :
    (G : Graph) → Edge (size G) → Edge (size G) → Set
  Completion G (α , t) (β , u) =
    Any.Any
      (λ x → proj₁ x ≡ β ×
        Any.Any (λ y → proj₁ y ≡ α × Bisimilar G (proj₂ x) (proj₂ y))
          (edges G u))
      (edges G t)

  completion? :
    (G : Graph) → BisimDec G → (left right : Edge (size G))
    → Dec (Completion G left right)
  completion? G bisimT? (α , t) (β , u) =
    Any.any? (λ x → (proj₁ x ≟Action β) ×?
      Any.any? (λ y → (proj₁ y ≟Action α) ×? bisimT? (proj₂ x) (proj₂ y))
        (edges G u))
      (edges G t)

  completion/sound :
    ∀ {G α t β u}
    → Completion G (α , t) (β , u)
    → Σ[ v ∈ State G ] Σ[ w ∈ State G ]
        _-<_>->_ {G} t β v × _-<_>->_ {G} u α w × Bisimilar G v w
  completion/sound c
    with find c
  ... | (_ , v) , v∈ , refl , c′
    with find c′
  ...   | (_ , w) , w∈ , refl , vw =
    v , w , listed⇒step v∈ , listed⇒step w∈ , vw

  completion/complete :
    ∀ {G α t β u v w}
    → _-<_>->_ {G} t β v → _-<_>->_ {G} u α w → Bisimilar G v w
    → Completion G (α , t) (β , u)
  completion/complete grβ grα vw =
    lose (step⇒listed grβ) (refl , lose (step⇒listed grα) (refl , vw))

  Commutes :
    (G : Graph) → Edge (size G) → Edge (size G) → Set
  Commutes G (α , t) (β , u) =
    α ⋄ᵇ β → Completion G (α , t) (β , u)

  commutes? :
    (G : Graph) → BisimDec G → (left right : Edge (size G))
    → Dec (Commutes G left right)
  commutes? G bisimT? left@(α , _) right@(β , _) =
    (α ⋄ᵇ? β) →? completion? G bisimT? left right

  -- Vacuous: `⋄ᵇ` includes `≢`.
  commutes/refl : ∀ {G} (edge : Edge (size G)) → Commutes G edge edge
  commutes/refl _ (α≢α , _) = ⊥-elim (α≢α refl)

  allPairs/member :
    ∀ {A : Set}
      {_R_ : A → A → Set}
      {xs : List A}
      {x y : A}
    → (∀ z → z R z)
    → (∀ {u v} → u R v → v R u)
    → AllPairs _R_ xs
    → x ∈ xs
    → y ∈ xs
    → x R y
  allPairs/member reflexive symmetric Pairs.[] ()
  allPairs/member reflexive symmetric
    (head Pairs.∷ pairs)
    (Any.here refl)
    (Any.here refl) =
    reflexive _
  allPairs/member reflexive symmetric
    (head Pairs.∷ pairs)
    (Any.here refl)
    (Any.there y∈) =
    All.lookup head y∈
  allPairs/member reflexive symmetric
    (head Pairs.∷ pairs)
    (Any.there x∈)
    (Any.here refl) =
    symmetric (All.lookup head x∈)
  allPairs/member reflexive symmetric
    (head Pairs.∷ pairs)
    (Any.there x∈)
    (Any.there y∈) =
    allPairs/member reflexive symmetric pairs x∈ y∈

  -- `allPairs/member` at `Both R`, whose symmetry is free.
  allPairs/both :
    ∀ {A : Set}{R : A → A → Set}{xs : List A}{x y : A}
    → (∀ z → R z z) → AllPairs (Both R) xs → x ∈ xs → y ∈ xs → R x y
  allPairs/both {R = R} r pairs x∈ y∈ =
    proj₁
      (allPairs/member {_R_ = Both R} (both/refl {R = R} r) (λ (a , b) → b , a)
        pairs x∈ y∈)

  record LocalConditions (G : Graph) : Set where
    field
      determinism :
        ∀ s → AllPairs (SameTarget G) (edges G s)

      choice :
        ∀ s → AllPairs (Both RecvCoherent) (edges G s)

      labels :
        ∀ s → All (LabelsAfter G s) (edges G s)

      diamond :
        ∀ s → AllPairs (Both (Commutes G)) (edges G s)

  open LocalConditions

  determinismConditions? :
    (G : Graph) → BisimDec G
    → Dec (∀ s → AllPairs (SameTarget G) (edges G s))
  determinismConditions? G bisimT? =
    Fin.all? (λ s → Pairs.allPairs? (sameTarget? {G} bisimT?) (edges G s))

  choiceConditions? :
    (G : Graph)
    → Dec (∀ s → AllPairs (Both RecvCoherent) (edges G s))
  choiceConditions? G =
    Fin.all?
      (λ s → Pairs.allPairs? (both? recvCoherent?) (edges G s))

  communicationsConditions? :
    (G : Graph) → Dec (∀ s → All (CommunicationsAfter G s) (edges G s))
  communicationsConditions? G =
    Fin.all?
      (λ s → All.all? (communicationsAfter? G s) (edges G s))

  labelsConditions? :
    (G : Graph)
    → Dec (∀ s → All (LabelsAfter G s) (edges G s))
  labelsConditions? G =
    Fin.all?
      (λ s → All.all? (labelsAfter? G s) (edges G s))

  diamondConditions? :
    (G : Graph) → BisimDec G
    → Dec (∀ s → AllPairs (Both (Commutes G)) (edges G s))
  diamondConditions? G bisimT? =
    Fin.all?
      (λ s → Pairs.allPairs? (both? (commutes? G bisimT?)) (edges G s))

  localConditionsWith? :
    (G : Graph) → BisimDec G → Dec (LocalConditions G)
  localConditionsWith? G bisimT? =
    map′
      (λ (determinism′ , choice′ , labels′ , diamond′) →
         record
           { determinism = determinism′
           ; choice = choice′
           ; labels = labels′
           ; diamond = diamond′
           })
      (λ c →
         determinism c , choice c , labels c , diamond c)
      (determinismConditions? G bisimT?
        ×? choiceConditions? G
        ×? labelsConditions? G
        ×? diamondConditions? G bisimT?)

  -- The matrix is computed once, as a bound argument.
  localConditions? : (G : Graph) → Dec (LocalConditions G)
  localConditions? G =
    localConditionsWith? G (shared (approximation G) (λ _ _ → refl))
    where
      shared :
        (mat : Matrix G)
        → (∀ s t → related G mat s t ≡ bisim? G s t)
        → BisimDec G
      shared mat eqv s t =
        subst (λ b → Dec (T b)) (eqv s t) (T? (related G mat s t))

  determinism/sound :
    ∀ {G s α t t′}
    → BisimulationCorrect G
    → (conditions : LocalConditions G)
    → _-<_>->_ {G} s α t
    → _-<_>->_ {G} s α t′
    → BTheory._~_ (graphTheory G) t t′
  determinism/sound {G = G} {s = s} correct conditions gr gr′ =
    Equivalence.to correct
      (allPairs/member
        (λ _ _ → Equivalence.from correct ~refl)
        (λ same eq →
          Equivalence.from correct
            (~sym (Equivalence.to correct (same (sym eq)))))
        (determinism conditions s)
        (step⇒listed gr)
        (step⇒listed gr′)
        refl)
    where open BTheory (graphTheory G) using (~refl; ~sym)

  choice/sound :
    ∀ {G s α α′ t t′}
    → (conditions : LocalConditions G)
    → _-<_>->_ {G} s α t
    → _-<_>->_ {G} s α′ t′
    → ∀ {Q} → Recv α Q → Q ∈α α′
    → comm α ≡ comm α′
  choice/sound
    {G = G} {s = s} conditions gr gr′ {Q} rQ included =
    allPairs/both {R = RecvCoherent} recvCoherent/refl
      (choice conditions s)
      (step⇒listed gr) (step⇒listed gr′)
      Q rQ included

  labels/sound :
    ∀ {G s t u v β γ γ′}
    → (conditions : LocalConditions G)
    → _-<_>->_ {G} s β t
    → _-<_>->_ {G} t γ′ v
    → β ⋄ᵇ γ′
    → _-<_>->_ {G} s γ u
    → comm γ′ ≡ comm γ
    → Σ[ w ∈ State G ] _-<_>->_ {G} s γ′ w
  labels/sound
    {G = G} {s = s} conditions grβ grⱼ idle grᵢ ceq =
    let after =
          All.lookup
            (labels conditions s)
            (step⇒listed grβ)
        sources =
          All.lookup after (step⇒listed grⱼ) idle
        available =
          All.lookup sources (step⇒listed grᵢ) ceq
        target , member = available/target available
    in target , listed⇒step member

  diamond/sound :
    ∀ {G s t u α β}
    → BisimulationCorrect G
    → (conditions : LocalConditions G)
    → _-<_>->_ {G} s α t
    → _-<_>->_ {G} s β u
    → α ⋄ᵇ β
    → Σ[ v ∈ State G ] Σ[ w ∈ State G ]
        _-<_>->_ {G} t β v × _-<_>->_ {G} u α w
          × BTheory._~_ (graphTheory G) v w
  diamond/sound {G = G} {s = s} correct conditions grα grβ independent =
    let v , w , grv , grw , vw =
          completion/sound
            (allPairs/both {R = Commutes G} (commutes/refl {G = G})
              (diamond conditions s)
              (step⇒listed grα) (step⇒listed grβ)
              independent)
    in v , w , grv , grw , Equivalence.to correct vw

  wellBehaved :
    (G : Graph) → BisimulationCorrect G → LocalConditions G
    → WellBehaved (graphTheory G)
  wellBehaved G correct conditions =
    record
      { choice = λ gr gr′ → choice/sound conditions gr gr′
      ; determinism = determinism/sound correct conditions
      ; labels = labels/sound conditions
      ; diamond = diamond/sound correct conditions
      }

  -- ══════════════════════════════════════════════════════════════════
  --  The synchronous instance
  -- ══════════════════════════════════════════════════════════════════

  -- `α` is `P`'s multicast to a nonempty set not containing `P`.
  SendsAt : Action → Fin N → Set
  SendsAt α P =
    Σ[ Qs ∈ PartSet ] Σ[ c ∈ Choice ]
      P ∉ Qs × Nonempty Qs × α ≡ P ⟶ Qs # c

  sendsAt? : ∀ α P → Dec (SendsAt α P)
  sendsAt? α P with ev α P in eq
  ... | nothing =
    no λ { (Qs , c , _ , _ , refl) → bad (trans (sym eq) (ev-sender {P} {Qs} {c})) }
    where bad : ∀ {e} → nothing ≡ just e → ⊥
          bad ()
  ... | just ((？ _) # _) =
    no λ { (Qs , c , _ , _ , refl) → bad (trans (sym eq) (ev-sender {P} {Qs} {c})) }
    where bad : ∀ {R c Qs c′} → just ((？ R) # c) ≡ just ((! Qs) # c′) → ⊥
          bad ()
  ... | just ((! Qs) # c) =
    map′ (λ b → Qs , c , b) from
      (¬? (P ∈? Qs) ×? nonempty? Qs ×? (α ≟Action (P ⟶ Qs # c)))
    where
      from : SendsAt α P → P ∉ Qs × Nonempty Qs × α ≡ P ⟶ Qs # c
      from (Qs′ , c′ , b@(_ , _ , refl))
        with trans (sym eq) (ev-sender {P} {Qs′} {c′})
      ... | refl = b

  -- Literally `Synchronous.balanced`'s conclusion.
  BalancedEdge : Edge n → Set
  BalancedEdge (α , _) = Σ[ P ∈ Fin N ] SendsAt α P

  balanced? : (edge : Edge n) → Dec (BalancedEdge edge)
  balanced? (α , _) = Fin.any? (sendsAt? α)

  record SyncConditions (G : Graph) : Set where
    field
      balanced :
        ∀ s → All BalancedEdge (edges G s)

      communications :
        ∀ s → All (CommunicationsAfter G s) (edges G s)

  open SyncConditions

  syncConditions? : (G : Graph) → Dec (SyncConditions G)
  syncConditions? G =
    map′
      (λ (balanced′ , communications′) →
         record { balanced = balanced′ ; communications = communications′ })
      (λ c → balanced c , communications c)
      (Fin.all? (λ s → All.all? balanced? (edges G s))
        ×? communicationsConditions? G)

  balanced/sound :
    ∀ {G s α t}
    → (conditions : SyncConditions G)
    → _-<_>->_ {G} s α t
    → Σ[ P ∈ Fin N ] Σ[ Qs ∈ PartSet ] Σ[ c ∈ Choice ]
        P ∉ Qs × Nonempty Qs × α ≡ P ⟶ Qs # c
  balanced/sound {G = G} {s = s} conditions gr =
    All.lookup (balanced conditions s) (step⇒listed gr)

  communications/sound :
    ∀ {G s t u β γ}
    → (conditions : SyncConditions G)
    → _-<_>->_ {G} s β t
    → _-<_>->_ {G} t γ u
    → β ∥ᵇ γ
    → Σ[ v ∈ State G ] _-<_>->_ {G} s γ v
  communications/sound
    {G = G} {s = s} conditions grβ grγ idle =
    let after =
          All.lookup
            (communications conditions s)
            (step⇒listed grβ)
        available =
          All.lookup after (step⇒listed grγ) idle
        target , member = available/target available
    in target , listed⇒step member

  synchronous :
    (G : Graph) → SyncConditions G → Synchronous (graphTheory G)
  synchronous G conditions =
    record
      { balanced = balanced/sound conditions
      ; communications = communications/sound conditions
      }
