import Mathlib

/-!
# Distributive law of the non-empty list comonad over the non-empty list monad

Source: https://mathoverflow.net/questions/455373 (asked by BenjaminLion)
Credit: formalized by @fabiengrilleau

Let `W = (L, ε, δ)` be the non-empty list comonad on sets (`ε` returns the head of a list, `δ`
returns the list of its non-empty tails, `δ [x₁, x₂, x₃] = [[x₁, x₂, x₃], [x₂, x₃], [x₃]]`) and
`M = (L, η, μ)` the non-empty list monad (`η x = [x]`, `μ` is concatenation). A distributive law of
the comonad `W` over the monad `M` is a natural transformation `ξ : W M ⇒ M W` with
* `ξ ∘ W η = η W` and `ξ ∘ W μ = μ W ∘ M ξ ∘ ξ M` (compatibility with the monad);
* `M ε ∘ ξ = ε M` and `M δ ∘ ξ = ξ W ∘ W ξ ∘ δ M` (compatibility with the comonad).
The asker shows that the "all choices" candidate fails the counit law, and that with the
non-empty set monad (`η x = {x}`, `μ` is union) the same candidate fails the comultiplication law.
The questions: does a distributive law of `W` over `M` exist? What if `M` is replaced by the
non-empty set monad (keeping `W`)? How would one prove that no such law exists?

No answer or comment was posted when the page was read on 2026-11-29 UTC. The answers below and
their proofs are this submission's own.

Formalization. Sets are `Type`s and natural transformations are families of functions indexed by
`α : Type`, natural for every function `f : α → β`. A non-empty list `[a, a₂, …, aₙ]` is stored
as the pair `(a, [a₂, …, aₙ]) : α × List α` of its head and its tail (`NEList α`); a non-empty
subset is `NESet α := {s : Set α // s.Nonempty}`, all non-empty subsets as in the question
(`P(X) ∖ {∅}`). The four laws are written out pointwise, each with its types:
* unit: `ξ_α (W η_α w) = η_{Wα} w` for `w : W α`;
* multiplication: `ξ_α (W μ_α z) = μ_{Wα} (M ξ_α (ξ_{Mα} z))` for `z : W M M α`;
* counit: `M ε_α (ξ_α x) = ε_{Mα} x` for `x : W M α`;
* comultiplication: `M δ_α (ξ_α x) = ξ_{Wα} (W ξ_α (δ_{Mα} x))` for `x : W M α`.
The statement asserts that a distributive law exists for the non-empty list monad and that none
exists for the non-empty set monad.
-/

namespace OMA.S_mo_455373

/-- A non-empty list `[a, a₂, …, aₙ]`, stored as `(a, [a₂, …, aₙ])`. -/
abbrev NEList (α : Type) : Type := α × List α

namespace NEList

variable {α β : Type}

/-- The list that `(a, as)` stands for: `a :: as`. -/
def toList (p : NEList α) : List α := p.1 :: p.2

/-- The functor `L` on maps: apply `f` to every entry. -/
def map (f : α → β) (p : NEList α) : NEList β := (f p.1, p.2.map f)

/-- The unit `η x = [x]` of the monad. -/
def pure (a : α) : NEList α := (a, [])

/-- The multiplication `μ [l₁, …, lₙ] = l₁ ++ ⋯ ++ lₙ` of the monad. -/
def join (L : NEList (NEList α)) : NEList α := (L.1.1, L.1.2 ++ (L.2.map toList).flatten)

/-- The counit `ε [x₁, …, xₙ] = x₁` of the comonad. -/
def head (p : NEList α) : α := p.1

/-- The non-empty tails `[[b₁, …, bₖ], [b₂, …, bₖ], …, [bₖ]]` of a list `[b₁, …, bₖ]`. -/
def tailsAux : List α → List (NEList α)
  | [] => []
  | b :: bs => (b, bs) :: tailsAux bs

/-- The comultiplication `δ [x₁, …, xₙ] = [[x₁, …, xₙ], [x₂, …, xₙ], …, [xₙ]]` of the comonad. -/
def tails (p : NEList α) : NEList (NEList α) := (p, tailsAux p.2)

end NEList

/-- A non-empty subset of `α`. -/
abbrev NESet (α : Type) : Type := {s : Set α // s.Nonempty}

namespace NESet

variable {α β : Type}

/-- The functor on maps: the image under `f`. -/
def map (f : α → β) (s : NESet α) : NESet β := ⟨f '' s.1, s.2.image f⟩

/-- The unit `η x = {x}` of the monad. -/
def pure (a : α) : NESet α := ⟨{a}, Set.singleton_nonempty a⟩

/-- The multiplication of the monad: the union of a non-empty set of non-empty sets. -/
def join (S : NESet (NESet α)) : NESet α :=
  ⟨⋃ s ∈ S.1, s.1, by
    obtain ⟨s, hs⟩ := S.2
    obtain ⟨a, ha⟩ := s.2
    exact ⟨a, Set.mem_biUnion hs ha⟩⟩

end NESet

/-- `ξ : W M ⇒ M W` is a distributive law of the non-empty list comonad `W` over the non-empty list
monad `M`: naturality, then the unit, multiplication, counit and comultiplication laws. -/
def IsDistribLawList (ξ : ∀ α : Type, NEList (NEList α) → NEList (NEList α)) : Prop :=
  (∀ (α β : Type) (f : α → β) (x : NEList (NEList α)),
      ξ β (NEList.map (NEList.map f) x) = NEList.map (NEList.map f) (ξ α x)) ∧
  (∀ (α : Type) (w : NEList α), ξ α (NEList.map NEList.pure w) = NEList.pure w) ∧
  (∀ (α : Type) (z : NEList (NEList (NEList α))),
      ξ α (NEList.map NEList.join z) = NEList.join (NEList.map (ξ α) (ξ (NEList α) z))) ∧
  (∀ (α : Type) (x : NEList (NEList α)), NEList.map NEList.head (ξ α x) = NEList.head x) ∧
  (∀ (α : Type) (x : NEList (NEList α)),
      NEList.map NEList.tails (ξ α x) = ξ (NEList α) (NEList.map (ξ α) (NEList.tails x)))

/-- `ξ : W M ⇒ M W` is a distributive law of the non-empty list comonad `W` over the non-empty set
monad `M`: naturality, then the unit, multiplication, counit and comultiplication laws. -/
def IsDistribLawSet (ξ : ∀ α : Type, NEList (NESet α) → NESet (NEList α)) : Prop :=
  (∀ (α β : Type) (f : α → β) (x : NEList (NESet α)),
      ξ β (NEList.map (NESet.map f) x) = NESet.map (NEList.map f) (ξ α x)) ∧
  (∀ (α : Type) (w : NEList α), ξ α (NEList.map NESet.pure w) = NESet.pure w) ∧
  (∀ (α : Type) (z : NEList (NESet (NESet α))),
      ξ α (NEList.map NESet.join z) = NESet.join (NESet.map (ξ α) (ξ (NESet α) z))) ∧
  (∀ (α : Type) (x : NEList (NESet α)), NESet.map NEList.head (ξ α x) = NEList.head x) ∧
  (∀ (α : Type) (x : NEList (NESet α)),
      NESet.map NEList.tails (ξ α x) = ξ (NEList α) (NEList.map (ξ α) (NEList.tails x)))

theorem main :
    (∃ ξ : ∀ α : Type, NEList (NEList α) → NEList (NEList α), IsDistribLawList ξ) ∧
    ¬ ∃ ξ : ∀ α : Type, NEList (NESet α) → NESet (NEList α), IsDistribLawSet ξ := by
  sorry

end OMA.S_mo_455373
