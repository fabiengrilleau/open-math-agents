import OMAStatements.S_oeis_a335379
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Multiset.Fintype
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ComputeDegree

/-!
# OEIS A335379: the uniform bound two

Put `T = X^a * (X+1)^b`. In characteristic two, `Phi_7(T+1) = Phi_7(T)`.
For the integral lift `H = Phi_7(T)`, with `n = a+b`, we prove

  disc(H) = (-1)^n * 7^(5*n) * sum (A^i * B^(6-i)),
  A = (-1)^a * a^a * b^b, B = n^n.

Unless `a = 2` or `b = 2`, this discriminant is 1 modulo 8 whenever
`n > 2` and the Mersenne polynomial is irreducible. The required direction
of the Stickelberger--Swan theorem is proved below from Vandermonde
determinants, symmetric polynomials, and Frobenius permutation cycles.
It forces an even number of distinct irreducible factors. Consequently
only `k = 2` and `k = n-2` can contribute to the count.

Reference: R. G. Swan, Factorization of polynomials over finite fields,
Pacific J. Math. 12 (1962), 1099-1106,
https://msp.org/pjm/1962/12-3/pjm-v12-n3-p27-p.pdf .
-/

/-
The Leibniz-part lemmas below are adapted from TauCetiProject/TauCeti,
commit 510426f4bb9bc65a174b97310d795389b2ff62c4,
TauCeti/LinearAlgebra/Matrix/LeibnizPart.lean.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
The remaining development proves the registered OEIS A335379 bound.
-/

namespace Swan
open Equiv Equiv.Perm Finset Matrix

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing R] [CommRing S]

noncomputable def part (M : Matrix ι ι R) (s : ℤˣ) : R :=
  ∑ σ : Perm ι with sign σ = s, ∏ i, M (σ i) i

theorem part_eq_ite (M : Matrix ι ι R) (s : ℤˣ) :
    part M s = ∑ σ : Perm ι, if sign σ = s then ∏ i, M (σ i) i else 0 := by
  rw [part, sum_filter]

theorem parts_add (M : Matrix ι ι R) : part M 1 + part M (-1) = M.permanent := by
  rw [part_eq_ite, part_eq_ite, ← sum_add_distrib, permanent]
  refine sum_congr rfl fun σ _ ↦ ?_
  rcases Int.units_eq_one_or (sign σ) with h | h <;> simp [h]

theorem part_submatrix (M : Matrix ι ι R) (ρ : Perm ι) (s : ℤˣ) :
    part (M.submatrix ρ id) s = part M (sign ρ * s) := by
  rw [part_eq_ite, part_eq_ite, eq_comm, ← Equiv.sum_comp (Equiv.mulLeft ρ)]
  simp

theorem parts_mul_submatrix (M : Matrix ι ι R) (ρ : Perm ι) :
    part (M.submatrix ρ id) 1 * part (M.submatrix ρ id) (-1) =
      part M 1 * part M (-1) := by
  rcases Int.units_eq_one_or (sign ρ) with h | h <;>
    simp [part_submatrix, h, mul_comm]

theorem part_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (M : Matrix ι ι R) (s : ℤˣ) :
    part (M.map f) s = f (part M s) := by
  simp [part, map_sum, map_prod]

theorem parts_sub (M : Matrix ι ι R) : part M 1 - part M (-1) = M.det := by
  rw [part_eq_ite, part_eq_ite, ← sum_sub_distrib, det_apply]
  refine sum_congr rfl fun σ _ ↦ ?_
  rcases Int.units_eq_one_or (sign σ) with h | h <;> simp [h]

theorem det_sq (M : Matrix ι ι R) :
    M.det ^ 2 = M.permanent ^ 2 - 4 * (part M 1 * part M (-1)) := by
  rw [← parts_sub, ← parts_add]
  ring

theorem map_vandermonde {n : ℕ} (f : R →+* S) (v : Fin n → R) :
    (vandermonde v).map f = vandermonde (fun i ↦ f (v i)) := by
  ext i j
  simp

theorem even_perm_of_parts {K : Type*} [Field K] [CharP K 2]
    {n : ℕ} (v : Fin n → K) (σ : Perm (Fin n))
    (hσ : ∀ i, v (σ i) = (v i)^2)
    (hs : (vandermonde v).permanent = 1)
    (hu : part (vandermonde v) 1 * part (vandermonde v) (-1) = 0) :
    sign σ = 1 := by
  have hsum := parts_add (vandermonde v)
  rw [hs] at hsum
  have hp : part (vandermonde v) 1 = 0 ∨ part (vandermonde v) 1 = 1 := by
    rcases mul_eq_zero.mp hu with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [h] using hsum)
  have hm : (vandermonde v).map (frobenius K 2) =
      (vandermonde v).submatrix σ id := by
    ext i j
    simp only [Matrix.map_apply, vandermonde_apply, frobenius_def,
      submatrix_apply, id_eq, hσ]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hf : part (vandermonde v) (sign σ) = part (vandermonde v) 1 := by
    have hh := part_map (frobenius K 2) (vandermonde v) 1
    rw [hm, part_submatrix, mul_one] at hh
    rw [hh]
    rcases hp with h | h <;> simp [h]
  rcases Int.units_eq_one_or (sign σ) with h | h
  · exact h
  · rw [h] at hf
    rcases hp with hp | hp
    · simp [hf, hp] at hsum
    · have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
      have hh : (2 : K) = 1 := by simpa [hf, hp] using hsum
      exact (zero_ne_one (htwo.symm.trans hh)).elim

theorem integer_parity {s u : ℤ} (h : (s^2 - 4*u) % 8 = 1) :
    s % 2 = 1 ∧ u % 2 = 0 := by
  have hs0 := Int.emod_nonneg s (by norm_num : (8 : ℤ) ≠ 0)
  have hs1 := Int.emod_lt_of_pos s (by norm_num : (0 : ℤ) < 8)
  have hu0 := Int.emod_nonneg u (by norm_num : (2 : ℤ) ≠ 0)
  have hu1 := Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 2)
  have hm : (s^2 - 4*u) % 8 = ((s % 8)^2 - 4*(u % 2)) % 8 := by
    have hh : 4*u % 8 = 4*(u % 2) % 8 := by omega
    calc
      _ = (s^2 % 8 - (4*u) % 8) % 8 := Int.sub_emod _ _ _
      _ = ((s % 8)^2 % 8 - (4*(u % 2)) % 8) % 8 := by
        rw [hh]
        congr 2
        simpa only [pow_two] using Int.mul_emod s s 8
      _ = _ := (Int.sub_emod _ _ _).symm
  rw [hm] at h
  interval_cases hs : s % 8 <;> interval_cases hu : u % 2 <;>
    norm_num [hs, hu] at h <;> omega

noncomputable def universalV (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
  vandermonde MvPolynomial.X

theorem rename_universalV (n : ℕ) (σ : Perm (Fin n)) :
    (universalV n).map (MvPolynomial.rename σ) = (universalV n).submatrix σ id := by
  ext i j
  simp [universalV]

theorem permanent_symmetric (n : ℕ) : ((universalV n).permanent).IsSymmetric := by
  intro σ
  have hmap : (MvPolynomial.rename σ) ((universalV n).permanent) =
      ((universalV n).map (MvPolynomial.rename σ)).permanent := by
    simp [permanent, map_sum, map_prod]
  rw [hmap, rename_universalV, permanent_permute_cols]

theorem product_symmetric (n : ℕ) :
    (part (universalV n) 1 * part (universalV n) (-1)).IsSymmetric := by
  intro σ
  rw [map_mul, ← part_map (MvPolynomial.rename (R := ℤ) σ),
    ← part_map (MvPolynomial.rename (R := ℤ) σ),
    rename_universalV, parts_mul_submatrix]

theorem symmetric_evaluation {n : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (hp : p.IsSymmetric) : ∃ q : MvPolynomial (Fin n) ℤ,
    ∀ (K : Type*) [CommRing K] (v : Fin n → K),
      MvPolynomial.aeval v p = MvPolynomial.aeval
        (fun i : Fin n ↦ MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ (i.val+1))) q := by
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (R := ℤ)
    (σ := Fin n) (n := n) (by simp) ⟨p, hp⟩
  refine ⟨q, ?_⟩
  intro K _ v
  have he : (MvPolynomial.esymmAlgHom (Fin n) ℤ n q).val = p :=
    congrArg Subtype.val hq
  rw [← he, MvPolynomial.esymmAlgHom_apply]
  have hh : (MvPolynomial.aeval v).comp
      (MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℤ (i.val+1))) =
      MvPolynomial.aeval (fun i : Fin n ↦
        MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ (i.val+1))) := by
    ext i
    simp
  exact DFunLike.congr_fun hh q

noncomputable def symmetricRepr {n : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (hp : p.IsSymmetric) : MvPolynomial (Fin n) ℤ :=
  (MvPolynomial.esymmAlgEquiv (Fin n) ℤ (by simp)).symm ⟨p, hp⟩

theorem symmetricRepr_spec {n : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (hp : p.IsSymmetric) :
    MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℤ (i.val+1))
      (symmetricRepr p hp) = p := by
  have h := (MvPolynomial.esymmAlgEquiv (Fin n) ℤ (n := n) (by simp)).apply_symm_apply ⟨p, hp⟩
  have hh := congrArg Subtype.val h
  change (MvPolynomial.esymmAlgHom (Fin n) ℤ n (symmetricRepr p hp)).val = p at hh
  rwa [MvPolynomial.esymmAlgHom_apply] at hh

theorem eval_symmetricRepr {n : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (hp : p.IsSymmetric) {K : Type*} [CommRing K] (v : Fin n → K) :
    MvPolynomial.aeval (fun i : Fin n ↦
      MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ (i.val+1)))
      (symmetricRepr p hp) = MvPolynomial.aeval v p := by
  calc
    _ = MvPolynomial.aeval v
        (MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℤ (i.val+1))
          (symmetricRepr p hp)) := (MvPolynomial.comp_aeval_apply _ _ _).symm
    _ = _ := congrArg (MvPolynomial.aeval v) (symmetricRepr_spec p hp)

noncomputable def sumPoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  symmetricRepr (universalV n).permanent (permanent_symmetric n)

noncomputable def productPoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  symmetricRepr (part (universalV n) 1 * part (universalV n) (-1)) (product_symmetric n)

noncomputable def discPoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  sumPoly n ^ 2 - 4 * productPoly n

noncomputable def elem {n : ℕ} {K : Type*} [CommRing K] (v : Fin n → K) (i : Fin n) : K :=
  MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ (i.val+1))

theorem eval_universalV {n : ℕ} {K : Type*} [CommRing K] (v : Fin n → K) :
    (universalV n).map (MvPolynomial.aeval v) = vandermonde v := by
  ext i j
  simp [universalV]

theorem eval_sumPoly {n : ℕ} {K : Type*} [CommRing K] (v : Fin n → K) :
    MvPolynomial.aeval (elem v) (sumPoly n) = (vandermonde v).permanent := by
  change MvPolynomial.aeval (fun i : Fin n ↦
    MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ (i.val+1))) _ = _
  rw [sumPoly, eval_symmetricRepr]
  simp [permanent, universalV, vandermonde, map_sum, map_prod]

theorem eval_productPoly {n : ℕ} {K : Type*} [CommRing K] (v : Fin n → K) :
    MvPolynomial.aeval (elem v) (productPoly n) =
      part (vandermonde v) 1 * part (vandermonde v) (-1) := by
  change MvPolynomial.aeval (fun i : Fin n ↦
    MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ (i.val+1))) _ = _
  rw [productPoly, eval_symmetricRepr, map_mul,
    ← part_map (MvPolynomial.aeval (R := ℤ) v),
    ← part_map (MvPolynomial.aeval (R := ℤ) v), eval_universalV]

theorem eval_discPoly {n : ℕ} {K : Type*} [CommRing K] (v : Fin n → K) :
    MvPolynomial.aeval (elem v) (discPoly n) = (vandermonde v).det ^ 2 := by
  rw [discPoly, map_sub, map_pow, map_mul, map_ofNat, eval_sumPoly,
    eval_productPoly, det_sq]

theorem cast_aeval {n : ℕ} {K : Type*} [CommRing K] (c : Fin n → ℤ)
    (q : MvPolynomial (Fin n) ℤ) :
    (MvPolynomial.aeval c q : K) = MvPolynomial.aeval (fun i ↦ (c i : K)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Int.cast_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Int.cast_mul, MvPolynomial.aeval_X, hp]

theorem sign_of_discriminant_residue {n : ℕ} {K : Type*} [Field K] [CharP K 2]
    (v : Fin n → K) (σ : Perm (Fin n)) (c : Fin n → ℤ)
    (hσ : ∀ i, v (σ i) = (v i)^2)
    (hc : elem v = fun i ↦ (c i : K))
    (hd : MvPolynomial.aeval c (discPoly n) % 8 = 1) : sign σ = 1 := by
  have hd' : ((MvPolynomial.aeval c (sumPoly n))^2 -
      4*(MvPolynomial.aeval c (productPoly n))) % 8 = 1 := by
    simpa [discPoly] using hd
  obtain ⟨hs, hu⟩ := integer_parity hd'
  apply even_perm_of_parts v σ hσ
  · rw [← eval_sumPoly, hc, ← cast_aeval]
    rw [CharP.intCast_eq_intCast_mod K 2]
    norm_num only [Nat.cast_ofNat, hs, Int.cast_one]
  · rw [← eval_productPoly, hc, ← cast_aeval]
    rw [CharP.intCast_eq_intCast_mod K 2]
    norm_num only [Nat.cast_ofNat, hu, Int.cast_zero]

section Cycles

variable {K : Type*} [Field K] [Algebra (ZMod 2) K] [Finite K]

noncomputable abbrev frob : K ≃ₐ[ZMod 2] K :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K

theorem frob_apply (x : K) : frob x = x^2 := by
  simp [frob, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]

theorem root_perm_pow {n : ℕ} (v : Fin n → K) (σ : Perm (Fin n))
    (hσ : ∀ i, v (σ i) = (v i)^2) (m : ℕ) (i : Fin n) :
    v ((σ^m) i) = (frob^m) (v i) := by
  induction m with
  | zero => rfl
  | succ m hm =>
    rw [pow_succ' σ, Perm.mul_apply, hσ, hm, pow_succ' frob,
      AlgEquiv.mul_apply, frob_apply]

theorem sameCycle_iff_minpoly [Normal (ZMod 2) K] {n : ℕ} (v : Fin n → K) (hv : Function.Injective v)
    (σ : Perm (Fin n)) (hσ : ∀ i, v (σ i) = (v i)^2) (i j : Fin n) :
    σ.SameCycle i j ↔ minpoly (ZMod 2) (v i) = minpoly (ZMod 2) (v j) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    rw [← hm, root_perm_pow v σ hσ]
    exact (minpoly.algEquiv_eq (frob^m) (v i)).symm
  · intro h
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit K).mp h.symm
    obtain ⟨m, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      (ZMod 2) K).2 g
    refine ⟨(m.val : ℤ), ?_⟩
    rw [zpow_natCast]
    apply hv
    rw [root_perm_pow v σ hσ]
    exact hg

theorem card_image_same_fibers {α β γ : Type*} (s : Finset α)
    (f : α → β) (g : α → γ)
    [DecidableEq β] [DecidableEq γ]
    (h : ∀ i ∈ s, ∀ j ∈ s, f i = f j ↔ g i = g j) :
    (s.image f).card = (s.image g).card := by
  classical
  let pick (a : β) (ha : a ∈ s.image f) : α := (Finset.mem_image.mp ha).choose
  have hp (a : β) (ha : a ∈ s.image f) : pick a ha ∈ s ∧ f (pick a ha) = a :=
    (Finset.mem_image.mp ha).choose_spec
  apply Finset.card_bij (fun a ha ↦ g (pick a ha))
  · intro a ha
    exact Finset.mem_image.mpr ⟨pick a ha, (hp a ha).1, rfl⟩
  · intro a ha b hb hab
    have hh := (h _ (hp a ha).1 _ (hp b hb).1).mpr hab
    simpa only [(hp a ha).2, (hp b hb).2] using hh
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    have ha : f i ∈ s.image f := Finset.mem_image.mpr ⟨i, hi, rfl⟩
    refine ⟨f i, ha, ?_⟩
    exact (h _ (hp _ ha).1 i hi).mp (hp _ ha).2

theorem cycleOf_eq_iff {n : ℕ} (σ : Perm (Fin n))
    (hfix : ∀ i, σ i ≠ i) (i j : Fin n) :
    σ.cycleOf i = σ.cycleOf j ↔ σ.SameCycle i j := by
  constructor
  · intro h
    by_contra hn
    have hh := congrArg (fun p : Perm (Fin n) ↦ p j) h
    rw [cycleOf_apply_of_not_sameCycle hn, cycleOf_apply_self] at hh
    exact hfix j hh.symm
  · exact SameCycle.cycleOf_eq

theorem cycleFactors_image {n : ℕ} (σ : Perm (Fin n)) (hfix : ∀ i, σ i ≠ i) :
    σ.cycleFactorsFinset = Finset.univ.image σ.cycleOf := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (cycle_is_cycleOf hi hc).symm⟩
  · rintro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hfix i))

theorem card_cycles_eq_card_minpolys [Normal (ZMod 2) K] {n : ℕ}
    (v : Fin n → K) (hv : Function.Injective v) (σ : Perm (Fin n))
    (hσ : ∀ i, v (σ i) = (v i)^2) (hfix : ∀ i, σ i ≠ i) :
    σ.cycleType.card = (Finset.univ.image (fun i ↦ minpoly (ZMod 2) (v i))).card := by
  classical
  rw [cycleType_def, Multiset.card_map, ← Finset.card_def, cycleFactors_image σ hfix]
  exact card_image_same_fibers _ _ _ (fun i _ j _ ↦
    (cycleOf_eq_iff σ hfix i j).trans (sameCycle_iff_minpoly v hv σ hσ i j))

theorem minpolys_eq_factors {n : ℕ} (f : Polynomial (ZMod 2)) (hf : f ≠ 0)
    (v : Fin n → K)
    (hr : ∀ i, Polynomial.aeval (v i) f = 0)
    (ha : ∀ x : K, Polynomial.aeval x f = 0 → ∃ i, v i = x)
    (hsp : (f.map (algebraMap (ZMod 2) K)).Splits) :
    Finset.univ.image (fun i ↦ minpoly (ZMod 2) (v i)) =
      (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
  classical
  ext p
  rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf]
  constructor
  · intro hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨minpoly.irreducible (Algebra.IsIntegral.isIntegral (v i)),
      minpoly.monic (Algebra.IsIntegral.isIntegral (v i)), minpoly.dvd _ _ (hr i)⟩
  · rintro ⟨hp, hpm, hpf⟩
    have hfn : f.map (algebraMap (ZMod 2) K) ≠ 0 := by
      exact Polynomial.map_ne_zero hf
    have hps := hsp.of_dvd hfn (Polynomial.map_dvd (algebraMap (ZMod 2) K) hpf)
    have hpd : (p.map (algebraMap (ZMod 2) K)).degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hp.natDegree_pos)
    obtain ⟨x, hx⟩ := hps.exists_eval_eq_zero hpd
    have hx' : Polynomial.aeval x p = 0 := by simpa using hx
    have hxf : Polynomial.aeval x f = 0 := by
      obtain ⟨q, rfl⟩ := hpf
      rw [map_mul, hx', zero_mul]
    obtain ⟨i, rfl⟩ := ha x hxf
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
      (minpoly.eq_of_irreducible_of_monic hp hx' hpm).symm⟩

theorem factor_parity_of_root_data [Normal (ZMod 2) K] [CharP K 2] {n : ℕ}
    (f : Polynomial (ZMod 2)) (hf : f ≠ 0) (v : Fin n → K)
    (hv : Function.Injective v) (σ : Perm (Fin n))
    (hσ : ∀ i, v (σ i) = (v i)^2) (hfix : ∀ i, σ i ≠ i)
    (hr : ∀ i, Polynomial.aeval (v i) f = 0)
    (ha : ∀ x : K, Polynomial.aeval x f = 0 → ∃ i, v i = x)
    (hsp : (f.map (algebraMap (ZMod 2) K)).Splits)
    (c : Fin n → ℤ) (hc : elem v = fun i ↦ (c i : K))
    (hd : MvPolynomial.aeval c (discPoly n) % 8 = 1) (hn : Even n) :
    Even (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card := by
  have hs := sign_of_discriminant_residue v σ c hσ hc hd
  have hsupport : σ.support = Finset.univ := by ext i; simp [hfix]
  rw [sign_of_cycleType, sum_cycleType, hsupport, Finset.card_univ, Fintype.card_fin,
    card_cycles_eq_card_minpolys v hv σ hσ hfix,
    minpolys_eq_factors f hf v hr ha hsp] at hs
  have hh : Even (n + (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card) :=
    (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp hs
  exact (Nat.even_add.mp hh).mp hn

theorem injective_of_discriminant_residue [CharP K 2] {n : ℕ}
    (v : Fin n → K) (c : Fin n → ℤ) (hc : elem v = fun i ↦ (c i : K))
    (hd : MvPolynomial.aeval c (discPoly n) % 8 = 1) : Function.Injective v := by
  have hpar := integer_parity (by
    simpa only [discPoly, map_sub, map_pow, map_mul, map_ofNat] using hd)
  have hs : (vandermonde v).permanent = 1 := by
    rw [← eval_sumPoly, hc, ← cast_aeval, CharP.intCast_eq_intCast_mod K 2]
    norm_num only [Nat.cast_ofNat, hpar.1, Int.cast_one]
  apply Matrix.det_vandermonde_ne_zero_iff.mp
  rw [← parts_sub]
  have hsum := parts_add (vandermonde v)
  rw [hs] at hsum
  simpa only [CharTwo.sub_eq_add, hsum] using (one_ne_zero : (1 : K) ≠ 0)

theorem exists_root_perm {n : ℕ} (f : Polynomial (ZMod 2)) (v : Fin n → K)
    (hv : Function.Injective v)
    (hr : ∀ i, Polynomial.aeval (v i) f = 0)
    (ha : ∀ x : K, Polynomial.aeval x f = 0 → ∃ i, v i = x) :
    ∃ σ : Perm (Fin n), ∀ i, v (σ i) = (v i)^2 := by
  classical
  have hri (i : Fin n) : Polynomial.aeval (frob (v i)) f = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    simp [hr]
  choose t ht using fun i ↦ ha (frob (v i)) (hri i)
  have hinj : Function.Injective t := by
    intro i j h
    apply hv
    apply frob.injective
    rw [← ht i, ← ht j, h]
  refine ⟨Equiv.ofBijective t ⟨hinj, (Finite.injective_iff_surjective).mp hinj⟩, ?_⟩
  intro i
  exact (ht i).trans (frob_apply _)

end Cycles

theorem multiset_root_vector {K : Type*} (s : Multiset K) {n : ℕ} (hn : s.card = n) :
    ∃ v : Fin n → K, Finset.univ.val.map v = s := by
  classical
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simp [hn] : Fintype.card s = n)).symm
  refine ⟨fun i ↦ (e i : K), ?_⟩
  simpa only [Multiset.map_map, Function.comp_def] using
    (congrArg (Multiset.map (fun x : s ↦ (x : K)))
      (Multiset.map_univ_val_equiv e)).trans (Multiset.map_univ_coe s)

noncomputable def coeffVector {K : Type*} [CommRing K] (f : Polynomial K) :
    Fin f.natDegree → K := fun i ↦ (-1)^(i.val+1) * f.coeff (f.natDegree-(i.val+1))

theorem elem_eq_coeffVector {K : Type*} [Field K] (f : Polynomial K) (hf : f.Monic)
    (v : Fin f.natDegree → K) (hv : Finset.univ.val.map v = f.roots) :
    elem v = coeffVector f := by
  have hcard : f.roots.card = f.natDegree := by rw [← hv]; simp
  funext i
  change MvPolynomial.aeval v (MvPolynomial.esymm (Fin f.natDegree) ℤ (i.val+1)) = _
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hv]
  have hi : i.val+1 ≤ f.natDegree := i.isLt
  have hcoeff := Polynomial.coeff_eq_esymm_roots_of_card hcard
    (k := f.natDegree-(i.val+1)) (Nat.sub_le _ _)
  have he : f.natDegree-(f.natDegree-(i.val+1)) = i.val+1 := Nat.sub_sub_self hi
  rw [hf.leadingCoeff, one_mul, he] at hcoeff
  rw [coeffVector, hcoeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

noncomputable def integralDisc (f : Polynomial ℤ) : ℤ :=
  MvPolynomial.aeval (coeffVector f) (discPoly f.natDegree)

theorem elem_map_roots {K : Type*} [Field K] (f : Polynomial ℤ) (hf : f.Monic)
    (v : Fin f.natDegree → K)
    (hv : Finset.univ.val.map v = (f.map (Int.castRingHom K)).roots) :
    elem v = fun i ↦ ((coeffVector f i : ℤ) : K) := by
  let g := f.map (Int.castRingHom K)
  have hd : g.natDegree = f.natDegree := hf.natDegree_map _
  have hcard : g.roots.card = g.natDegree := by rw [← hv, hd]; simp
  funext i
  change MvPolynomial.aeval v (MvPolynomial.esymm (Fin f.natDegree) ℤ (i.val+1)) = _
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hv]
  have hi : i.val+1 ≤ f.natDegree := i.isLt
  have hcoeff := Polynomial.coeff_eq_esymm_roots_of_card hcard
    (k := f.natDegree-(i.val+1)) (by rw [hd]; omega)
  rw [hd, (hf.map _).leadingCoeff, one_mul,
    Nat.sub_sub_self hi] at hcoeff
  change _ = (((-1 : ℤ)^(i.val+1) * f.coeff (f.natDegree-(i.val+1)) : ℤ) : K)
  push_cast
  simp only [g, Polynomial.coeff_map, Int.coe_castRingHom] at hcoeff
  rw [hcoeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem swan_no_linear_factors (f : Polynomial ℤ) (hf : f.Monic)
    (hn : Even f.natDegree) (hd : integralDisc f % 8 = 1)
    (h0 : (f.map (Int.castRingHom (ZMod 2))).eval 0 ≠ 0)
    (h1 : (f.map (Int.castRingHom (ZMod 2))).eval 1 ≠ 0) :
    Even (UniqueFactorizationMonoid.normalizedFactors
      (f.map (Int.castRingHom (ZMod 2)))).toFinset.card := by
  classical
  let bar := f.map (Int.castRingHom (ZMod 2))
  let K := bar.SplittingField
  have hbar : bar.Monic := hf.map _
  have hmap : bar.map (algebraMap (ZMod 2) K) = f.map (Int.castRingHom K) := by
    rw [Polynomial.map_map]
    congr 1
  have hsp : (f.map (Int.castRingHom K)).Splits := by
    rw [← hmap]
    exact Polynomial.SplittingField.splits bar
  have hdeg : (f.map (Int.castRingHom K)).natDegree = f.natDegree := hf.natDegree_map _
  obtain ⟨v, hv⟩ := multiset_root_vector (f.map (Int.castRingHom K)).roots
    (hsp.natDegree_eq_card_roots.symm.trans hdeg)
  have hc := elem_map_roots f hf v hv
  have hvinj := injective_of_discriminant_residue v (coeffVector f) hc hd
  have hg0 : f.map (Int.castRingHom K) ≠ 0 := (hf.map _).ne_zero
  have hr (i : Fin f.natDegree) : Polynomial.aeval (v i) bar = 0 := by
    have hmem : v i ∈ (f.map (Int.castRingHom K)).roots := by
      rw [← hv]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hx := (Polynomial.mem_roots hg0).mp hmem
    rw [← hmap] at hx
    simpa using hx
  have ha (x : K) (hx : Polynomial.aeval x bar = 0) : ∃ i, v i = x := by
    have hmem : x ∈ (f.map (Int.castRingHom K)).roots := by
      rw [← hmap]
      apply (Polynomial.mem_roots (hbar.map _).ne_zero).mpr
      simpa using hx
    rw [← hv] at hmem
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
    exact ⟨i, hi⟩
  obtain ⟨σ, hσ⟩ := exists_root_perm bar v hvinj hr ha
  have hfix (i : Fin f.natDegree) : σ i ≠ i := by
    intro hi
    have hx : (v i)^2 = v i := by rw [← hσ i, hi]
    have hz : v i * (v i - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, hx, sub_self]
    rcases mul_eq_zero.mp hz with hx0 | hx1
    · have hh := hr i
      rw [hx0] at hh
      have he := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := K) (0 : ZMod 2) bar
      simp only [map_zero] at he
      rw [he] at hh
      apply h0
      apply (algebraMap (ZMod 2) K).injective
      simpa only [map_zero] using hh
    · have hx1' : v i = 1 := sub_eq_zero.mp hx1
      have hh := hr i
      rw [hx1'] at hh
      have he := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := K) (1 : ZMod 2) bar
      simp only [map_one] at he
      rw [he] at hh
      apply h1
      apply (algebraMap (ZMod 2) K).injective
      simpa only [map_zero] using hh
  exact factor_parity_of_root_data bar hbar.ne_zero v hvinj σ hσ hfix hr ha
    (Polynomial.SplittingField.splits bar) (coeffVector f) hc hd hn

theorem off_diag_vandermonde {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) :
    (∏ i : Fin n, ∏ j ∈ ({i} : Finset (Fin n))ᶜ, (v i-v j)) =
      (-1 : K)^(n*(n-1)/2) * (vandermonde v).det^2 := by
  classical
  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun j i ↦ v i-v j)]
  have hh (i j : Fin n) : (v i-v j)*(v j-v i) = (-1 : K)*(v j-v i)^2 := by ring
  simp_rw [hh, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ i : Fin n, (Finset.Ioi i).card) = n*(n-1)/2 := by
    calc
      _ = ∑ i : Fin n, (Fin.revPerm i).val := by
        apply Finset.sum_congr rfl
        intro i _
        simp [Fin.card_Ioi, Fin.revPerm, Nat.sub_sub, Nat.add_comm]
      _ = ∑ i : Fin n, i.val := Equiv.sum_comp Fin.revPerm _
      _ = _ := (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n).trans (Finset.sum_range_id n)
  rw [hsum, det_vandermonde]
  congr 1
  simp only [Finset.prod_pow]

theorem eval_deriv_root_product {K : Type*} [CommRing K] {n : ℕ}
    (v : Fin n → K) (i : Fin n) :
    Polynomial.eval (v i) (Polynomial.derivative
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (v j)))) =
      ∏ j ∈ ({i} : Finset (Fin n))ᶜ, (v i-v j) := by
  classical
  have hp := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun j ↦ (Polynomial.X - Polynomial.C (v j) : Polynomial K)) (Finset.mem_univ i)
  rw [← hp, Polynomial.derivative_mul]
  simp [Polynomial.eval_prod, Finset.compl_eq_univ_sdiff, Finset.sdiff_singleton_eq_erase]

theorem resultant_derivative_roots {K : Type*} [Field K] (f : Polynomial K)
    (hf : f.Monic) (hsp : f.Splits) {n : ℕ} (hdeg : f.natDegree = n) (v : Fin n → K)
    (hv : Finset.univ.val.map v = f.roots) :
    f.resultant f.derivative f.natDegree (f.natDegree-1) =
      (-1 : K)^(f.natDegree*(f.natDegree-1)/2) * (vandermonde v).det^2 := by
  subst n
  classical
  rw [Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_derivative_le f) hsp,
    hf.leadingCoeff, one_pow, one_mul, ← hv, Multiset.map_map]
  have hp : f = ∏ j : Fin f.natDegree, (Polynomial.X - Polynomial.C (v j)) := by
    have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf
      (hsp.natDegree_eq_card_roots.symm)
    rw [← hv, Multiset.map_map] at h
    exact h.symm
  change (∏ i : Fin f.natDegree, Polynomial.eval (v i) f.derivative) = _
  calc
    _ = ∏ i : Fin f.natDegree, ∏ j ∈ ({i} : Finset (Fin f.natDegree))ᶜ, (v i-v j) := by
      apply Finset.prod_congr rfl
      intro i _
      conv_lhs => rw [hp]
      exact eval_deriv_root_product v i
    _ = _ := off_diag_vandermonde v

theorem integralDisc_eq_signed_resultant (f : Polynomial ℤ) (hf : f.Monic) :
    integralDisc f = (-1 : ℤ)^(f.natDegree*(f.natDegree-1)/2) *
      f.resultant f.derivative f.natDegree (f.natDegree-1) := by
  classical
  let fq := f.map (Int.castRingHom ℚ)
  let K := fq.SplittingField
  have hmap : fq.map (algebraMap ℚ K) = f.map (Int.castRingHom K) := by
    rw [Polynomial.map_map]
    congr 1
  have hsp : (f.map (Int.castRingHom K)).Splits := by
    rw [← hmap]
    exact Polynomial.SplittingField.splits fq
  have hdeg : (f.map (Int.castRingHom K)).natDegree = f.natDegree := hf.natDegree_map _
  obtain ⟨v, hv⟩ := multiset_root_vector (f.map (Int.castRingHom K)).roots
    (hsp.natDegree_eq_card_roots.symm.trans hdeg)
  have hc := elem_map_roots f hf v hv
  have hdisc : (integralDisc f : K) = (vandermonde v).det^2 := by
    rw [integralDisc, cast_aeval, ← hc, eval_discPoly]
  have hres := resultant_derivative_roots (f.map (Int.castRingHom K))
    (hf.map _) hsp hdeg v hv
  rw [hdeg, Polynomial.derivative_map, Polynomial.resultant_map_map] at hres
  simp only [Int.coe_castRingHom] at hres
  apply (Int.cast_injective (α := K))
  change (integralDisc f : K) =
    (((-1 : ℤ)^(f.natDegree*(f.natDegree-1)/2) *
      f.resultant f.derivative f.natDegree (f.natDegree-1) : ℤ) : K)
  rw [Int.cast_mul (α := K), Int.cast_pow (R := K), Int.cast_neg (R := K), Int.cast_one]
  rw [hdisc]
  rw [hres, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem resultant_sub_C_comp {K : Type*} [Field K] (T g : Polynomial K)
    (hT : T.Monic) (hTpos : 0 < T.natDegree) (c : K)
    (hsp : (T-Polynomial.C c).Splits) :
    (T-Polynomial.C c).resultant (g.comp T) = (g.eval c)^T.natDegree := by
  classical
  have hm : (T-Polynomial.C c).Monic := hT.sub_of_left
    ((Polynomial.degree_C_le).trans_lt (Polynomial.natDegree_pos_iff_degree_pos.mp hTpos))
  rw [Polynomial.resultant_eq_prod_eval _ _ _ le_rfl hsp, hm.leadingCoeff,
    one_pow, one_mul]
  have he (x : K) (hx : x ∈ (T-Polynomial.C c).roots) :
      (g.comp T).eval x = g.eval c := by
    have hh := (Polynomial.mem_roots hm.ne_zero).mp hx
    have hh' : T.eval x = c := by simpa only [Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] using hh
    simp [Polynomial.eval_comp, hh']
  rw [Multiset.map_congr rfl he, Multiset.map_const', Multiset.prod_replicate,
    ← hsp.natDegree_eq_card_roots, Polynomial.natDegree_sub_C]

theorem resultant_comp_monic {K : Type*} [Field K] [IsAlgClosed K]
    (f g T : Polynomial K) (hf : f.Monic) (hT : T.Monic) (hTpos : 0 < T.natDegree) :
    (f.comp T).resultant (g.comp T) = (f.resultant g)^T.natDegree := by
  classical
  have hsp : f.Splits := IsAlgClosed.splits f
  obtain ⟨v, hv⟩ := multiset_root_vector f.roots hsp.natDegree_eq_card_roots.symm
  have hp : f = ∏ j : Fin f.natDegree, (Polynomial.X - Polynomial.C (v j)) := by
    have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf
      hsp.natDegree_eq_card_roots.symm
    rw [← hv, Multiset.map_map] at h
    exact h.symm
  have hcp : f.comp T = ∏ j : Fin f.natDegree, (T - Polynomial.C (v j)) := by
    conv_lhs => rw [hp, Polynomial.prod_comp]
    simp
  have hm (j : Fin f.natDegree) : (T-Polynomial.C (v j)).Monic := hT.sub_of_left
    ((Polynomial.degree_C_le).trans_lt (Polynomial.natDegree_pos_iff_degree_pos.mp hTpos))
  rw [hcp, Polynomial.resultant_prod_left]
  · simp_rw [resultant_sub_C_comp T g hT hTpos _ (IsAlgClosed.splits _)]
    rw [Finset.prod_pow, Polynomial.resultant_eq_prod_eval _ _ _ le_rfl hsp,
      hf.leadingCoeff, one_pow, one_mul, ← hv, Multiset.map_map]
    rfl
  · simp only [(hm _).leadingCoeff, Finset.prod_const_one, ne_eq, one_ne_zero, not_false_eq_true]
  · exact le_rfl

end Swan

namespace A335379
open Polynomial Finset

noncomputable def C7 (R : Type*) [CommRing R] : Polynomial R :=
  X^6 + X^5 + X^4 + X^3 + X^2 + X + 1

theorem C7_monic (R : Type*) [CommRing R] [Nontrivial R] : (C7 R).Monic := by
  unfold C7
  monicity!

theorem C7_degree (R : Type*) [CommRing R] [Nontrivial R] : (C7 R).natDegree = 6 := by
  unfold C7
  compute_degree!

theorem C7_derivative (R : Type*) [CommRing R] :
    (C7 R).derivative = 6*X^5 + 5*X^4 + 4*X^3 + 3*X^2 + 2*X + 1 := by
  norm_num [C7, derivative_add, derivative_pow, map_ofNat]

theorem C7_derivative_degree (K : Type*) [Field K] [CharZero K] :
    (C7 K).derivative.natDegree = 5 := by
  rw [C7_derivative]
  compute_degree!

theorem C7_derivative_identity (R : Type*) [CommRing R] :
    (X - 1) * (C7 R).derivative = 7*X^6 - C7 R := by
  rw [C7_derivative]
  unfold C7
  ring

theorem C7_resultant_derivative (K : Type*) [Field K] [CharZero K] :
    (C7 K).resultant (C7 K).derivative = (7 : K)^5 := by
  have hp : (C7 K).natDegree ≤ 6 := (C7_degree K).le
  have hlin : (C7 K).resultant (X-1) 6 1 = 7 := by
    have hh := resultant_X_sub_C_right (C7 K) 6 (1 : K) hp
    rw [map_one] at hh
    norm_num [C7] at hh
    exact hh
  have hpow : (C7 K).resultant (7*X^6) 6 6 = (7 : K)^6 := by
    rw [show (7*X^6 : Polynomial K) = C 7 * X^6 by simp only [map_ofNat],
      resultant_C_mul_right, resultant_X_pow_right _ _ _ hp]
    norm_num [C7]
  have hsub : (C7 K).resultant (7*X^6-C7 K) 6 6 = (7 : K)^6 := by
    rw [show 7*X^6-C7 K = 7*X^6+C7 K*(-1) by ring,
      resultant_add_mul_right _ _ (-1) 6 6 (by simp) hp, hpow]
  have hm := resultant_mul_right (C7 K) (X-1) (C7 K).derivative 6 hp
  rw [C7_derivative_identity, C7_derivative_degree,
    show (X-1 : Polynomial K).natDegree = 1 by compute_degree!,
    hlin] at hm
  norm_num only at hm
  rw [hsub] at hm
  rw [C7_degree, C7_derivative_degree]
  apply mul_left_cancel₀ (by norm_num : (7 : K) ≠ 0)
  rw [← hm]
  ring

noncomputable def T (R : Type*) [CommRing R] (a b : ℕ) : Polynomial R :=
  X^a * (X+1)^b

noncomputable def H (R : Type*) [CommRing R] (a b : ℕ) : Polynomial R :=
  (C7 R).comp (T R a b)

theorem T_monic (R : Type*) [CommRing R] [Nontrivial R] (a b : ℕ) :
    (T R a b).Monic := (monic_X_pow a).mul ((monic_X_add_C 1).pow b)

theorem T_degree (R : Type*) [CommRing R] [Nontrivial R] (a b : ℕ) :
    (T R a b).natDegree = a+b := by
  unfold T
  rw [show (X+1 : Polynomial R) = X+C 1 by simp only [map_one]]
  rw [(monic_X_pow a).natDegree_mul ((monic_X_add_C 1).pow b), natDegree_X_pow,
    (monic_X_add_C 1).natDegree_pow, natDegree_X_add_C, mul_one]

theorem H_monic (R : Type*) [CommRing R] [Nontrivial R] (a b : ℕ) (hab : 0 < a+b) :
    (H R a b).Monic :=
  (C7_monic R).comp (T_monic R a b) (by rw [T_degree]; omega)

theorem H_degree (R : Type*) [CommRing R] [IsDomain R] (a b : ℕ) :
    (H R a b).natDegree = 6*(a+b) := by
  rw [H, natDegree_comp, C7_degree, T_degree]

theorem H_deriv_outer_resultant (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (a b : ℕ) (hab : 0 < a+b) :
    (H K a b).resultant ((C7 K).derivative.comp (T K a b)) = (7 : K)^(5*(a+b)) := by
  rw [H, Swan.resultant_comp_monic _ _ _ (C7_monic K) (T_monic K a b)
    (by rw [T_degree]; exact hab), C7_resultant_derivative, T_degree, ← pow_mul]

theorem T_derivative (R : Type*) [CommRing R] (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (T R a b).derivative = X^(a-1)*(X+1)^(b-1)*(C (a+b : R)*X+C (a : R)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simp only [T, derivative_mul, derivative_pow, derivative_X, derivative_add,
    derivative_one, add_zero, mul_one, Nat.succ_sub_one]
  simp only [pow_succ, Nat.cast_succ, map_add, map_natCast, map_one]
  ring

theorem H_eval_zero (R : Type*) [CommRing R] (a b : ℕ) (ha : 0 < a) :
    (H R a b).eval 0 = 1 := by simp [H, T, C7, eval_comp, ha.ne']

theorem H_eval_neg_one (R : Type*) [CommRing R] (a b : ℕ) (hb : 0 < b) :
    (H R a b).eval (-1) = 1 := by simp [H, T, C7, eval_comp, hb.ne']

theorem H_resultant_X (K : Type*) [Field K] (a b : ℕ) (ha : 0 < a) :
    (H K a b).resultant X = 1 := by
  have hh := resultant_X_pow_right (H K a b) (6*(a+b)) 1 (by rw [H_degree])
  rw [coeff_zero_eq_eval_zero, H_eval_zero K a b ha] at hh
  rw [pow_one (X : Polynomial K)] at hh
  norm_num [pow_mul] at hh
  simpa only [H_degree, natDegree_X, pow_one] using hh

theorem H_resultant_X_add_one (K : Type*) [Field K] (a b : ℕ) (hb : 0 < b) :
    (H K a b).resultant (X+1) = 1 := by
  have hh := resultant_X_add_C_right (H K a b) (6*(a+b)) (1 : K)
    (by rw [H_degree])
  rw [map_one, H_eval_neg_one K a b hb] at hh
  norm_num [pow_mul] at hh
  simpa only [H_degree, show (X+1 : Polynomial K).natDegree = 1 by compute_degree!] using hh

noncomputable def D7 {R : Type*} [CommRing R] (A B : R) : R :=
  A^6 + A^5*B + A^4*B^2 + A^3*B^3 + A^2*B^4 + A*B^5 + B^6

theorem D7_eval {K : Type*} [Field K] (A B : K) (hB : B ≠ 0) :
    B^6 * (C7 K).eval (A/B) = D7 A B := by
  simp only [C7, eval_add, eval_pow, eval_X, eval_one, D7]
  field_simp

theorem T_eval_critical (K : Type*) [Field K] [CharZero K] (a b : ℕ)
    (hab : 0 < a+b) :
    (T K a b).eval (-(a : K)/(a+b : K)) =
      ((-1 : K)^a * (a : K)^a * (b : K)^b)/(a+b : K)^(a+b) := by
  have hn : (a+b : K) ≠ 0 := by exact_mod_cast hab.ne'
  have he : -(a : K)/(a+b : K)+1 = (b : K)/(a+b : K) := by field_simp; ring
  simp only [T, eval_mul, eval_pow, eval_X, eval_add, eval_one, he]
  rw [div_pow, div_pow, ← mul_div_mul_comm, ← pow_add]
  congr 1
  rw [neg_eq_neg_one_mul, mul_pow]

theorem H_resultant_linear (K : Type*) [Field K] [CharZero K]
    (a b : ℕ) (hab : 0 < a+b) :
    (H K a b).resultant (C (a+b : K)*X+C (a : K)) =
      D7 ((-1 : K)^a * (a : K)^a * (b : K)^b) ((a+b : K)^(a+b)) := by
  have hn : (a+b : K) ≠ 0 := by exact_mod_cast hab.ne'
  have hl : C (a+b : K)*X+C (a : K) =
      C (a+b : K)*(X-C (-(a : K)/(a+b : K))) := by
    rw [mul_sub, ← C_mul]
    field_simp
    simp only [map_neg, sub_neg_eq_add]
  have hd : (C (a+b : K)*X+C (a : K)).natDegree = 1 := by
    compute_degree!
    omega
  rw [H_degree, hd, hl, resultant_C_mul_right,
    resultant_X_sub_C_right _ _ _ (by rw [H_degree])]
  rw [show (-1 : K)^(6*(a+b)) = 1 by rw [pow_mul]; norm_num]
  rw [one_mul, H, eval_comp, T_eval_critical K a b hab]
  have hpow : (a+b : K)^(6*(a+b)) = ((a+b : K)^(a+b))^6 := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hpow, D7_eval _ _ (pow_ne_zero _ hn)]

theorem res_mul {K : Type*} [Field K] (f g h : Polynomial K)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    f.resultant (g*h) = f.resultant g * f.resultant h := by
  rw [natDegree_mul hg hh]
  exact resultant_mul_right _ _ _ _ le_rfl

theorem res_pow {K : Type*} [Field K] (f g : Polynomial K) (hg : g ≠ 0) (m : ℕ) :
    f.resultant (g^m) = (f.resultant g)^m := by
  exact resultant_pow_right _ _ _ _ le_rfl (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg))

theorem H_resultant_T_derivative (K : Type*) [Field K] [CharZero K]
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (H K a b).resultant (T K a b).derivative =
      D7 ((-1 : K)^a * (a : K)^a * (b : K)^b) ((a+b : K)^(a+b)) := by
  have hab : 0 < a+b := by omega
  have hn : (a+b : K) ≠ 0 := by exact_mod_cast hab.ne'
  have hx : (X : Polynomial K) ≠ 0 := X_ne_zero
  have hx1 : (X+1 : Polynomial K) ≠ 0 := (monic_X_add_C (1 : K)).ne_zero
  have hlin : (C (a+b : K)*X+C (a : K) : Polynomial K) ≠ 0 := by
    have hdeg : (C (a+b : K)*X+C (a : K)).natDegree = 1 := by compute_degree!; omega
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [T_derivative K a b ha hb,
    res_mul _ _ _ (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hx1)) hlin,
    res_mul _ _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hx1),
    res_pow _ _ hx, res_pow _ _ hx1,
    H_resultant_X K a b ha, H_resultant_X_add_one K a b hb,
    one_pow, one_pow, one_mul, one_mul, H_resultant_linear K a b hab]

theorem H_resultant_derivative (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (H K a b).resultant (H K a b).derivative =
      (7 : K)^(5*(a+b)) *
      D7 ((-1 : K)^a * (a : K)^a * (b : K)^b) ((a+b : K)^(a+b)) := by
  have hab : 0 < a+b := by omega
  have hout : ((C7 K).derivative.comp (T K a b)) ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [natDegree_comp, C7_derivative_degree, T_degree]
    omega
  have hin : (T K a b).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [T_degree]; omega)
  have hder : (H K a b).derivative =
      (C7 K).derivative.comp (T K a b) * (T K a b).derivative := by
    simpa only [H, mul_comm] using derivative_comp (C7 K) (T K a b)
  rw [hder, res_mul _ _ _ hout hin, H_deriv_outer_resultant K a b hab,
    H_resultant_T_derivative K a b ha hb]

theorem sign_six_degree (R : Type*) [CommRing R] (n : ℕ) :
    (-1 : R)^((6*n)*(6*n-1)/2) = (-1 : R)^n := by
  by_cases hn : n = 0
  · simp [hn]
  have he : (6*n)*(6*n-1)/2 = 3*n*(6*n-1) := by
    rw [show (6*n)*(6*n-1) = (3*n*(6*n-1))*2 by ring, Nat.mul_div_cancel]
    norm_num
  rw [neg_one_pow_eq_pow_mod_two, he]
  have ho : (6*n-1)%2 = 1 := by omega
  have hp : (3*n*(6*n-1))%2 = n%2 := by simp [Nat.mul_mod, ho]
  rw [hp, ← neg_one_pow_eq_pow_mod_two]

theorem H_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ) :
    (H R a b).map φ = H S a b := by
  simp [H, T, C7, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]

theorem H_integralDisc (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Swan.integralDisc (H ℤ a b) =
      (-1 : ℤ)^(a+b) * 7^(5*(a+b)) *
      D7 ((-1 : ℤ)^a * (a : ℤ)^a * (b : ℤ)^b) ((a+b : ℤ)^(a+b)) := by
  have hab : 0 < a+b := by omega
  rw [Swan.integralDisc_eq_signed_resultant _ (H_monic ℤ a b hab),
    H_degree, sign_six_degree]
  have hd : (H ℤ a b).derivative.natDegree = 6*(a+b)-1 := by rw [natDegree_derivative, H_degree]
  rw [← hd]
  let K := AlgebraicClosure ℚ
  have he : (H K a b).natDegree = (H ℤ a b).natDegree := by rw [H_degree, H_degree]
  have hed : (H K a b).derivative.natDegree = (H ℤ a b).derivative.natDegree := by
    rw [natDegree_derivative, natDegree_derivative, he]
  have hr := Polynomial.resultant_map_map (H ℤ a b) (H ℤ a b).derivative
    (H ℤ a b).natDegree (H ℤ a b).derivative.natDegree (Int.castRingHom K)
  rw [← Polynomial.derivative_map, H_map, ← he, ← hed,
    H_resultant_derivative K a b ha hb] at hr
  rw [he, hed] at hr
  simp only [Int.coe_castRingHom] at hr
  apply Int.cast_injective (α := K)
  rw [Int.cast_mul (α := K), Int.cast_mul (α := K), Int.cast_mul (α := K)]
  rw [← H_degree ℤ a b, ← hr]
  dsimp only [K]
  simp only [D7, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_ofNat]
  ring

end A335379

namespace A335379

theorem odd_square_eight (m : ℕ) (hm : Odd m) : (m : ZMod 8)^2 = 1 := by
  obtain ⟨t, rfl⟩ := hm
  have h : ∀ x : ZMod 8, (2*x+1)^2 = 1 := by decide
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h (t : ZMod 8)

theorem even_power_eight (m : ℕ) (hm : Even m) (hge : 3 ≤ m) :
    (m : ZMod 8)^m = 0 := by
  have hcube : (m : ZMod 8)^3 = 0 := by
    obtain ⟨t, rfl⟩ := hm
    have h : ∀ x : ZMod 8, (x+x)^3 = 0 := by decide
    simpa only [Nat.cast_add] using h (t : ZMod 8)
  calc
    _ = (m : ZMod 8)^(3+(m-3)) := by rw [Nat.add_sub_of_le hge]
    _ = (m : ZMod 8)^3 * (m : ZMod 8)^(m-3) := pow_add _ _ _
    _ = 0 := by rw [hcube, zero_mul]

theorem sq_pow_of_sq_one {R : Type*} [Monoid R] {x : R} (hx : x^2 = 1) (m : ℕ) :
    (x^m)^2 = 1 := by rw [pow_right_comm, hx, one_pow]

theorem six_of_sq_one {R : Type*} [Monoid R] {x : R} (hx : x^2 = 1) : x^6 = 1 := by
  rw [show (6 : ℕ) = 2*3 by decide, pow_mul, hx, one_pow]

theorem odd_power_six_eight (m : ℕ) (hm : Odd m) : ((m : ZMod 8)^m)^6 = 1 :=
  six_of_sq_one (sq_pow_of_sq_one (odd_square_eight m hm) m)

theorem prefactor_eight (n : ℕ) : (-1 : ZMod 8)^n * 7^(5*n) = 1 := by
  rw [pow_mul, show (7 : ZMod 8)^5 = -1 by decide, ← mul_pow]
  norm_num

theorem D7_eight (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : 2 < a+b)
    (ha2 : a ≠ 2) (hb2 : b ≠ 2) (hne : ¬(Even a ∧ Even b)) :
    D7 ((-1 : ZMod 8)^a * (a : ZMod 8)^a * (b : ZMod 8)^b)
      ((a+b : ZMod 8)^(a+b)) = 1 := by
  by_cases hea : Even a
  · have hob : Odd b := Nat.not_even_iff_odd.mp (fun h ↦ hne ⟨hea, h⟩)
    have hga : 3 ≤ a := by have := Nat.even_iff.mp hea; omega
    have hz := even_power_eight a hea hga
    have hp := odd_power_six_eight (a+b) (hea.add_odd hob)
    simpa [D7, hz, Nat.cast_add] using hp
  · have hoa : Odd a := Nat.not_even_iff_odd.mp hea
    by_cases heb : Even b
    · have hgb : 3 ≤ b := by have := Nat.even_iff.mp heb; omega
      have hz := even_power_eight b heb hgb
      have hp := odd_power_six_eight (a+b) (hoa.add_even heb)
      simpa [D7, hz, Nat.cast_add] using hp
    · have hob : Odd b := Nat.not_even_iff_odd.mp heb
      have hz := even_power_eight (a+b) (hoa.add_odd hob) (by omega)
      have hs : ((-1 : ZMod 8)^a * (a : ZMod 8)^a * (b : ZMod 8)^b)^2 = 1 := by
        rw [mul_pow, mul_pow,
          sq_pow_of_sq_one (by norm_num : (-1 : ZMod 8)^2 = 1) a,
          sq_pow_of_sq_one (odd_square_eight a hoa) a,
          sq_pow_of_sq_one (odd_square_eight b hob) b]
        simp
      have hh := six_of_sq_one hs
      rw [show (a+b : ZMod 8)^(a+b) = 0 by simpa only [Nat.cast_add] using hz]
      simpa [D7] using hh

theorem H_disc_mod_eight (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : 2 < a+b)
    (ha2 : a ≠ 2) (hb2 : b ≠ 2) (hne : ¬(Even a ∧ Even b)) :
    Swan.integralDisc (H ℤ a b) % 8 = 1 := by
  have hcast : (Swan.integralDisc (H ℤ a b) : ZMod 8) = 1 := by
    rw [H_integralDisc a b ha hb]
    unfold D7
    push_cast
    have hd := D7_eight a b ha hb hn ha2 hb2 hne
    rw [D7] at hd
    simpa [D7, prefactor_eight] using hd
  have hh := (ZMod.intCast_eq_intCast_iff' (Swan.integralDisc (H ℤ a b)) 1 8).mp hcast
  simpa using hh

end A335379

namespace A335379
open Polynomial OMA.S_oeis_a335379

theorem C7_translate : (C7 (ZMod 2)).comp (X+1) = C7 (ZMod 2) := by
  norm_num [C7]
  ring_nf
  have h6 : (6 : Polynomial (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 → Polynomial (ZMod 2))
      (by decide : (6 : ZMod 2) = 0)
  have h21 : (21 : Polynomial (ZMod 2)) = 1 := by
    simpa only [map_ofNat, map_one] using congrArg (C : ZMod 2 → Polynomial (ZMod 2))
      (by decide : (21 : ZMod 2) = 1)
  have h35 : (35 : Polynomial (ZMod 2)) = 1 := by
    simpa only [map_ofNat, map_one] using congrArg (C : ZMod 2 → Polynomial (ZMod 2))
      (by decide : (35 : ZMod 2) = 1)
  have h7 : (7 : Polynomial (ZMod 2)) = 1 := by
    simpa only [map_ofNat, map_one] using congrArg (C : ZMod 2 → Polynomial (ZMod 2))
      (by decide : (7 : ZMod 2) = 1)
  simp [h6, h21, h35, h7]

theorem phi7_eq_H (a b : ℕ) :
    phi7 (T (ZMod 2) a b+1) = H (ZMod 2) a b := by
  have hh := congrArg (fun p : Polynomial (ZMod 2) ↦ p.comp (T (ZMod 2) a b)) C7_translate
  simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.one_comp] at hh
  rw [H, ← hh]
  simp [phi7, C7, Finset.sum_range_succ]
  ring

theorem irreducible_not_both_even (a b : ℕ)
    (hirr : Irreducible (T (ZMod 2) a b+1)) : ¬(Even a ∧ Even b) := by
  rintro ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
  have hs : T (ZMod 2) (c+c) (d+d)+1 = (T (ZMod 2) c d+1)^2 := by
    simp only [T, pow_add, mul_pow, CharTwo.add_sq, one_pow]
    ring
  rw [hs] at hirr
  exact not_irreducible_pow (by decide : (2 : ℕ) ≠ 1) hirr

theorem even_omega_unless_exponents_two (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hn : 2 < a+b) (ha2 : a ≠ 2) (hb2 : b ≠ 2)
    (hirr : Irreducible (T (ZMod 2) a b+1)) :
    Even (omega (phi7 (T (ZMod 2) a b+1))) := by
  have hd := H_disc_mod_eight a b ha hb hn ha2 hb2 (irreducible_not_both_even a b hirr)
  have hh := Swan.swan_no_linear_factors (H ℤ a b) (H_monic ℤ a b (by omega))
    (by rw [H_degree]; exact Even.mul_right (by decide : Even (6 : ℕ)) (a+b)) hd
    (by rw [H_map, H_eval_zero (ZMod 2) a b ha]; exact one_ne_zero)
    (by rw [H_map, ← show (-1 : ZMod 2) = 1 by decide,
      H_eval_neg_one (ZMod 2) a b hb]; exact one_ne_zero)
  simpa only [omega, phi7_eq_H, H_map] using hh

theorem bound : ∀ n : ℕ, 2 ≤ n → a n ≤ 2 := by
  classical
  intro n hn
  by_cases htwo : n = 2
  · subst n
    unfold a
    exact (Finset.card_filter_le _ _).trans (by decide)
  have hlarge : 2 < n := by omega
  unfold a
  apply le_trans (Finset.card_le_card (t := {2, n-2}) ?_)
  · simpa using Finset.card_insert_le 2 ({n-2} : Finset ℕ)
  intro k hk
  obtain ⟨hki, hirr, hodd⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hki
  have hkpos : 0 < k := by omega
  have hbpos : 0 < n-k := by omega
  have hsum : k+(n-k) = n := by omega
  by_contra hnot
  have hpair : k ≠ 2 ∧ k ≠ n-2 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hnot
  have hk2 : k ≠ 2 := hpair.1
  have hb2 : n-k ≠ 2 := by
    have hh : k ≠ n-2 := hpair.2
    omega
  have he := even_omega_unless_exponents_two k (n-k) hkpos hbpos
    (by omega) hk2 hb2 (by simpa only [M, T] using hirr)
  have ho : Odd (omega (phi7 (T (ZMod 2) k (n-k)+1))) := by simpa only [M, T] using hodd
  obtain ⟨r, hr⟩ := he
  obtain ⟨s, hs⟩ := ho
  omega

end A335379

theorem OMA.solution : type_of% @OMA.S_oeis_a335379.main := A335379.bound
