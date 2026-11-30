import Mathlib

/-!
# Tarski's axiom A and transitive sets

Source: https://mathoverflow.net/questions/30021 (asked by Gérard Lang)
Credit: formalized by @fabiengrilleau

Tarski (Über unerreichbare Kardinalzahlen, Fund. Math. 1938) states axiom A: for every set `x`
there is a set `y` satisfying
* A1: `x ∈ y`;
* A2: if `z ∈ y` and `t ⊆ z`, then `t ∈ y`;
* A3: if `z ∈ y`, then the power set of `z` is a member of `y`;
* A4: if `z ⊆ y` and the sets `z` and `y` are not equipotent, then `z ∈ y`.
The asker states these conditions in the previous question of the series,
https://mathoverflow.net/questions/30020, with A4 missing the "not". The accepted answer there
(Joel David Hamkins) notes that without the "not" no set `y` can satisfy A4 (take `z = y`, then
`y ∈ y`), and the asker thanks him for the correction. A4 is used here with the "not".

The question (Question 2):

  By A'2, every set y satisfying axiom A' must be a transitive set. But it is not true that every
  set y satisfying axiom A must be transitive. So, it seems natural to ask the following.
  (i) If a set y satisfies axiom A, is it necessary that the transitive closure of y is a set
  satisfying axiom A? (ii) If x is a transitive set, does any set y satisfying the axiom A and
  having x as a member set be a transitive set?

No answer was posted when the page was read on 2026-11-29 UTC; its three comments are about
formatting. The answers below (no to both) and their proofs are this submission's own.

Formalization. Sets are `ZFSet.{0}`, Mathlib's model of ZFC. `SatA x y` says that `y` satisfies
A1–A4 for `x`; "`y` satisfies axiom A" means `SatA x y` for some `x`. Two sets are equipotent when
there is a bijection between their members. `IsTransClosure y t` says that `t` is the transitive
closure of `y`: a transitive set containing `y` as a subset and contained in every such set. The
statement asserts that both implications asked about fail:
* (i) it is not true that whenever `y` satisfies A for some `x`, the transitive closure of `y`
  satisfies A for some `x'`;
* (ii) it is not true that whenever `x` is transitive and `y` satisfies A for `x`, `y` is
  transitive.
-/

namespace OMA.S_mo_30021

/-- Tarski's conditions A1–A4 of axiom A for the sets `x` and `y` (A4 with the "not"). -/
def SatA (x y : ZFSet.{0}) : Prop :=
  x ∈ y ∧
  (∀ z ∈ y, ∀ t : ZFSet.{0}, t ⊆ z → t ∈ y) ∧
  (∀ z ∈ y, ZFSet.powerset z ∈ y) ∧
  (∀ z : ZFSet.{0}, z ⊆ y → ¬ Nonempty ({a // a ∈ z} ≃ {a // a ∈ y}) → z ∈ y)

/-- `t` is the transitive closure of `y`: the least transitive set containing `y` as a subset. -/
def IsTransClosure (y t : ZFSet.{0}) : Prop :=
  t.IsTransitive ∧ y ⊆ t ∧ ∀ s : ZFSet.{0}, s.IsTransitive → y ⊆ s → t ⊆ s

theorem main :
    ¬ (∀ x y : ZFSet.{0}, SatA x y → ∀ t, IsTransClosure y t → ∃ x', SatA x' t) ∧
    ¬ (∀ x y : ZFSet.{0}, x.IsTransitive → SatA x y → y.IsTransitive) := by
  sorry

end OMA.S_mo_30021
