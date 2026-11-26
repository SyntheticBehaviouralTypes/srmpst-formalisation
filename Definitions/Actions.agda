open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin) renaming (_≟_ to _≟f_)
open import Data.Fin.Subset using (_∈_; _∉_; ⁅_⁆)
open import Data.Fin.Subset.Properties using (_∈?_; x∈⁅x⁆; x∈⁅y⁆⇒x≡y)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mapᵐ)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_,_; _×_; ∃-syntax; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Vec using (Vec; lookup; tabulate; map)
import Data.Vec.Properties as VecP
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; ¬_; ¬?; yes; no)
open import Relation.Nullary.Decidable using (_×?_; _→?_; dec-yes; dec-no)
import Data.Fin.Properties as FinP
open import Definitions.Expr using (Sort)

module Definitions.Actions (N : ℕ) where
  open import Definitions.Common(N)

  -- A label and the sort of its payload.
  record Choice : Set where
    constructor _<_>
    field
      label : ℕ
      sort : Sort

  infix 5 _<_>

  -- A send to a set of receivers, or a receive from one sender.  `？` is
  -- U+FF1F.
  data Shape : Set where
    !_ : PartSet → Shape
    ？_ : Part → Shape

  infix 6 !_ ？_

  record Event : Set where
    constructor _#_
    field
      shape : Shape
      choice : Choice

  -- Between _≡_ (4) and _<_> (5), so `e ≡ (! Qs) # i < S >` parses.
  infix 4.5 _#_

  -- One event per participant.
  Action : Set
  Action = Vec (Maybe Event) N

  Comm : Set
  Comm = Vec (Maybe Shape) N

  ev : Action → Part → Maybe Event
  ev α P = lookup α P

  comm : Action → Comm
  comm = map (mapᵐ Event.shape)

  infix 4 _∈α_ _∉α_

  -- r ∈ α: `r` has an event in `α`; r ∉ α is its negation.
  _∈α_ : Part → Action → Set
  P ∈α α = ∃[ e ] ev α P ≡ just e

  _∉α_ : Part → Action → Set
  P ∉α α = ¬ P ∈α α

  -- `P ∉ α` is `P`'s having no event in `α`.
  ≡nothing→∉α : ∀ {P α} → ev α P ≡ nothing → P ∉α α
  ≡nothing→∉α P∉ (e , eq) with trans (sym P∉) eq
  ... | ()

  ∉α→≡nothing : ∀ {P α} → P ∉α α → ev α P ≡ nothing
  ∉α→≡nothing {P} {α} ¬∈ with ev α P
  ... | nothing = refl
  ... | just e  = ⊥-elim (¬∈ (e , refl))

  _∈α?_ : (P : Part) → (α : Action) → Dec (P ∈α α)
  P ∈α? α with ev α P
  ... | nothing = no λ { (_ , ()) }
  ... | just e  = yes (e , refl)

  _∉α?_ : (P : Part) → (α : Action) → Dec (P ∉α α)
  P ∉α? α = ¬? (P ∈α? α)

  -- R ∈ α: a role of `R` takes part; R ∉ α is its negation.
  _∈αˢ_ : PartSet → Action → Set
  Ps ∈αˢ α = ∃[ P ] P ∈ Ps × P ∈α α

  _∉αˢ_ : PartSet → Action → Set
  Ps ∉αˢ α = ¬ Ps ∈αˢ α

  infix 4 _∈αˢ_ _∉αˢ_

  -- `Ps ∉ α`, one role at a time.
  ∉αˢ-at : ∀ {Ps α P} → Ps ∉αˢ α → P ∈ Ps → P ∉α α
  ∉αˢ-at Ps∉ P∈ P∈α = Ps∉ (_ , P∈ , P∈α)

  ∀∉→∉αˢ : ∀ {Ps α} → (∀ P → P ∈ Ps → P ∉α α) → Ps ∉αˢ α
  ∀∉→∉αˢ f (P , P∈ , P∈α) = f P P∈ P∈α

  _∈αˢ?_ : (Ps : PartSet) → (α : Action) → Dec (Ps ∈αˢ α)
  Ps ∈αˢ? α = FinP.any? λ P → (P ∈? Ps) ×? (P ∈α? α)

  _∉αˢ?_ : (Ps : PartSet) → (α : Action) → Dec (Ps ∉αˢ α)
  Ps ∉αˢ? α = ¬? (Ps ∈αˢ? α)

  -- A single role is the singleton set.
  ∈α→∈αˢ⁅⁆ : ∀ {P α} → P ∈α α → ⁅ P ⁆ ∈αˢ α
  ∈α→∈αˢ⁅⁆ {P} P∈α = P , x∈⁅x⁆ P , P∈α

  ∉α→∉αˢ⁅⁆ : ∀ {P α} → P ∉α α → ⁅ P ⁆ ∉αˢ α
  ∉α→∉αˢ⁅⁆ {P} P∉ (X , X∈ , X∈α) with x∈⁅y⁆⇒x≡y P X∈
  ... | refl = P∉ X∈α

  -- An action in which `P` acts differs from one in which it does not.
  ∈∉→≢ : ∀ {P α β} → P ∈α α → P ∉α β → α ≢ β
  ∈∉→≢ P∈α P∉β refl = P∉β P∈α

  Recv : Action → Part → Set
  Recv α Q = ∃[ P ] ∃[ c ] ev α Q ≡ just ((？ P) # c)

  Recv? : (α : Action) → (Q : Part) → Dec (Recv α Q)
  Recv? α Q with ev α Q
  ... | nothing           = no λ { (_ , _ , ()) }
  ... | just ((？ P) # c)  = yes (P , c , refl)
  ... | just ((! Qs) # c) = no λ { (_ , _ , ()) }

  Recv→∈α : ∀ {α Q} → Recv α Q → Q ∈α α
  Recv→∈α (_ , _ , eq) = _ , eq

  Send : Action → Part → Set
  Send α S = ∃[ Qs ] ∃[ c ] ev α S ≡ just ((! Qs) # c)

  Send? : (α : Action) → (S : Part) → Dec (Send α S)
  Send? α S with ev α S
  ... | nothing           = no λ { (_ , _ , ()) }
  ... | just ((! Qs) # c) = yes (Qs , c , refl)
  ... | just ((？ P) # c)  = no λ { (_ , _ , ()) }

  infix 4 _⋄ᵇ_ _∥ᵇ_

  -- Basic independence: distinct actions, no receiver of either taking
  -- part in the other.
  _⋄ᵇ_ : Action → Action → Set
  α ⋄ᵇ β = α ≢ β × (∀ Q → Recv α Q → Q ∉α β) × (∀ Q → Recv β Q → Q ∉α α)

  -- No participant of `β` takes part in `α`: the concurrency of a basic
  -- theory, where every role may be its own process.
  Apart : Action → Action → Set
  Apart α β = ∀ Z → Z ∈α β → Z ∉α α

  -- Basic concurrency: distinct actions sharing no participant.  (`Apart`
  -- alone would also relate an action without participants to itself.)
  _∥ᵇ_ : Action → Action → Set
  α ∥ᵇ β = α ≢ β × Apart α β

  -- Basic concurrency is included in basic independence.
  ∥ᵇ⇒⋄ᵇ : ∀ {α β} → α ∥ᵇ β → α ⋄ᵇ β
  ∥ᵇ⇒⋄ᵇ {α} {β} (α≢β , apart) =
    α≢β
    , (λ Q rQ Q∈β → apart Q Q∈β (Recv→∈α {α} {Q} rQ))
    , (λ Q rQ → apart Q (Recv→∈α {β} {Q} rQ))

  -- The balanced multicast: P sends c to every Q ∈ Qs, each receives it.
  ⟶-at : Part → PartSet → Choice → Part → Maybe Event
  ⟶-at P Qs c R with R ≟f P
  ... | yes _ = just ((! Qs) # c)
  ... | no _ with R ∈? Qs
  ...   | yes _ = just ((？ P) # c)
  ...   | no _  = nothing

  -- Likewise, so `α ≡ P ⟶ Qs # i < S >` parses.
  infix 4.5 _⟶_#_

  _⟶_#_ : Part → PartSet → Choice → Action
  P ⟶ Qs # c = tabulate (⟶-at P Qs c)

  -- The paper's point-to-point label `p ⇾ q : ℓ(t)`.
  infix 4.5 _⇾_#_

  _⇾_#_ : Part → Part → Choice → Action
  p ⇾ q # c = p ⟶ ⁅ q ⁆ # c

  private
    at-sender : ∀ {P Qs c} → ⟶-at P Qs c P ≡ just ((! Qs) # c)
    at-sender {P} rewrite FinP.≟-≡-refl P = refl

    at-recv : ∀ {P Qs c R} → R ≢ P → R ∈ Qs → ⟶-at P Qs c R ≡ just ((？ P) # c)
    at-recv {P} {Qs} {R = R} R≢P R∈
      rewrite FinP.≟-≢ R≢P | proj₂ (dec-yes (R ∈? Qs) R∈) = refl

    at-other : ∀ {P Qs c R} → R ≢ P → R ∉ Qs → ⟶-at P Qs c R ≡ nothing
    at-other {P} {Qs} {R = R} R≢P R∉
      rewrite FinP.≟-≢ R≢P | dec-no (R ∈? Qs) R∉ = refl

    at-inv : ∀ {P Qs c R e} → ⟶-at P Qs c R ≡ just e
           → (R ≡ P × e ≡ (! Qs) # c) ⊎ (R ≢ P × R ∈ Qs × e ≡ (？ P) # c)
    at-inv {P} {Qs} {R = R} eq with R ≟f P
    ... | yes R≡P = inj₁ (R≡P , sym (just-injective eq))
    ... | no R≢P with R ∈? Qs
    ...   | yes R∈ = inj₂ (R≢P , R∈ , sym (just-injective eq))
    at-inv () | no _ | no _

    ev-⟶ : ∀ {P Qs c} R → ev (P ⟶ Qs # c) R ≡ ⟶-at P Qs c R
    ev-⟶ {P} {Qs} {c} R = VecP.lookup∘tabulate (⟶-at P Qs c) R

  ev-sender : ∀ {P Qs c} → ev (P ⟶ Qs # c) P ≡ just ((! Qs) # c)
  ev-sender {P} {Qs} {c} = trans (ev-⟶ P) (at-sender {P} {Qs} {c})

  ev-recv : ∀ {P Qs c R} → R ≢ P → R ∈ Qs
          → ev (P ⟶ Qs # c) R ≡ just ((？ P) # c)
  ev-recv {R = R} R≢P R∈ = trans (ev-⟶ R) (at-recv R≢P R∈)

  ev-other : ∀ {P Qs c R} → R ≢ P → R ∉ Qs → ev (P ⟶ Qs # c) R ≡ nothing
  ev-other {R = R} R≢P R∉ = trans (ev-⟶ R) (at-other R≢P R∉)

  ev-inv : ∀ {P Qs c R e} → ev (P ⟶ Qs # c) R ≡ just e
         → (R ≡ P × e ≡ (! Qs) # c) ⊎ (R ≢ P × R ∈ Qs × e ≡ (？ P) # c)
  ev-inv {R = R} eq = at-inv (trans (sym (ev-⟶ R)) eq)

  private
    shape-just : ∀ (m : Maybe Event) {sh}
               → mapᵐ Event.shape m ≡ just sh → ∃[ c ] m ≡ just (sh # c)
    shape-just (just (sh # c)) refl = c , refl

  comm-ev : ∀ {α α′ Q sh c} → comm α ≡ comm α′ → ev α Q ≡ just (sh # c)
          → ∃[ c′ ] ev α′ Q ≡ just (sh # c′)
  comm-ev {α} {α′} {Q} ceq eq = shape-just (ev α′ Q)
    (trans (sym (VecP.lookup-map Q _ α′))
    (trans (cong (λ v → lookup v Q) (sym ceq))
    (trans (VecP.lookup-map Q _ α)
           (cong (mapᵐ Event.shape) eq))))

  comm-∈α : ∀ {α α′ Q} → comm α ≡ comm α′ → Q ∈α α → Q ∈α α′
  comm-∈α ceq ((sh # c) , eq) with comm-ev ceq eq
  ... | c′ , eq′ = (sh # c′) , eq′

  comm-Recv : ∀ {α α′ Q} → comm α ≡ comm α′ → Recv α Q → Recv α′ Q
  comm-Recv {α} {α′} {Q} ceq (P , c , eq) with comm-ev {α} {α′} {Q} ceq eq
  ... | c′ , eq′ = P , c′ , eq′

  ⋄ᵇ-sym : ∀ {α β} → α ⋄ᵇ β → β ⋄ᵇ α
  ⋄ᵇ-sym (α≢β , rα , rβ) = (λ eq → α≢β (sym eq)) , rβ , rα

  -- `_⋄ᵇ_` sees only who sends and who receives, and that the actions
  -- differ.
  ⋄ᵇ-comm : ∀ {α β β′} → comm β′ ≡ comm β → β′ ≢ α → α ⋄ᵇ β → α ⋄ᵇ β′
  ⋄ᵇ-comm {α} {β} {β′} ceq β′≢α (_ , rα , rβ) =
    (λ eq → β′≢α (sym eq))
    , (λ Q rQ Q∈β′ → rα Q rQ (comm-∈α {β′} {β} {Q} ceq Q∈β′))
    , (λ Q rQ → rβ Q (comm-Recv {β′} {β} {Q} ceq rQ))
