import OMAStatements.S_oeis_a335379
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.ComputeDegree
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

/-
The Leibniz-part lemmas below are adapted from TauCetiProject/TauCeti,
commit 510426f4bb9bc65a174b97310d795389b2ff62c4,
TauCeti/LinearAlgebra/Matrix/LeibnizPart.lean.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
The remaining development is a working formalization for OEIS A335379.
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

namespace Swan
open Equiv Equiv.Perm Finset Matrix

theorem odd_perm_of_parts {K : Type*} [Field K] [CharP K 2]
    {n : ℕ} (v : Fin n → K) (σ : Perm (Fin n))
    (hσ : ∀ i, v (σ i) = (v i)^2)
    (hs : (vandermonde v).permanent = 1)
    (hu : part (vandermonde v) 1 * part (vandermonde v) (-1) = 1) :
    sign σ = -1 := by
  have hsum := parts_add (vandermonde v)
  rw [hs] at hsum
  have hm : (vandermonde v).map (frobenius K 2) =
      (vandermonde v).submatrix σ id := by
    ext i j
    simp only [Matrix.map_apply, vandermonde_apply, frobenius_def,
      submatrix_apply, id_eq, hσ]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rcases Int.units_eq_one_or (sign σ) with he | ho
  · have hh := part_map (frobenius K 2) (vandermonde v) 1
    rw [hm, part_submatrix, mul_one, he] at hh
    have hx : (part (vandermonde v) 1)^2 = part (vandermonde v) 1 := by
      simpa only [frobenius_def] using hh.symm
    have hz : part (vandermonde v) 1 * (part (vandermonde v) 1 - 1) = 0 := by
      rw [mul_sub, mul_one, ← pow_two, hx, sub_self]
    rcases mul_eq_zero.mp hz with hz | hz
    · simp [hz] at hu
    · have hfirst : part (vandermonde v) 1 = 1 := sub_eq_zero.mp hz
      have hsecond : part (vandermonde v) (-1) = 0 := by
        rw [hfirst] at hsum
        exact add_left_cancel (hsum.trans (add_zero 1).symm)
      simp [hsecond] at hu
  · exact ho

theorem integer_parity_five {s u : ℤ} (h : (s^2 - 4*u) % 8 = 5) :
    s % 2 = 1 ∧ u % 2 = 1 := by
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

theorem sign_of_discriminant_five {n : ℕ} {K : Type*} [Field K] [CharP K 2]
    (v : Fin n → K) (σ : Perm (Fin n)) (c : Fin n → ℤ)
    (hσ : ∀ i, v (σ i) = (v i)^2)
    (hc : elem v = fun i ↦ (c i : K))
    (hd : MvPolynomial.aeval c (discPoly n) % 8 = 5) : sign σ = -1 := by
  have hd' : ((MvPolynomial.aeval c (sumPoly n))^2 -
      4*(MvPolynomial.aeval c (productPoly n))) % 8 = 5 := by
    simpa [discPoly] using hd
  obtain ⟨hs, hu⟩ := integer_parity_five hd'
  apply odd_perm_of_parts v σ hσ
  · rw [← eval_sumPoly, hc, ← cast_aeval]
    rw [CharP.intCast_eq_intCast_mod K 2]
    norm_num only [Nat.cast_ofNat, hs, Int.cast_one]
  · rw [← eval_productPoly, hc, ← cast_aeval]
    rw [CharP.intCast_eq_intCast_mod K 2]
    norm_num only [Nat.cast_ofNat, hu, Int.cast_one]

theorem injective_of_discriminant_five {K : Type*} [Field K] [CharP K 2] {n : ℕ}
    (v : Fin n → K) (c : Fin n → ℤ) (hc : elem v = fun i ↦ (c i : K))
    (hd : MvPolynomial.aeval c (discPoly n) % 8 = 5) : Function.Injective v := by
  have hpar := integer_parity_five (by
    simpa only [discPoly, map_sub, map_pow, map_mul, map_ofNat] using hd)
  have hs : (vandermonde v).permanent = 1 := by
    rw [← eval_sumPoly, hc, ← cast_aeval, CharP.intCast_eq_intCast_mod K 2]
    norm_num only [Nat.cast_ofNat, hpar.1, Int.cast_one]
  apply Matrix.det_vandermonde_ne_zero_iff.mp
  rw [← parts_sub]
  have hsum := parts_add (vandermonde v)
  rw [hs] at hsum
  simpa only [CharTwo.sub_eq_add, hsum] using (one_ne_zero : (1 : K) ≠ 0)

theorem factor_odd_of_root_data {K : Type*} [Field K] [Algebra (ZMod 2) K] [Finite K]
    [Normal (ZMod 2) K] [CharP K 2] {n : ℕ}
    (f : Polynomial (ZMod 2)) (hf : f ≠ 0) (v : Fin n → K)
    (hv : Function.Injective v) (σ : Perm (Fin n))
    (hσ : ∀ i, v (σ i) = (v i)^2) (hfix : ∀ i, σ i ≠ i)
    (hr : ∀ i, Polynomial.aeval (v i) f = 0)
    (ha : ∀ x : K, Polynomial.aeval x f = 0 → ∃ i, v i = x)
    (hsp : (f.map (algebraMap (ZMod 2) K)).Splits)
    (c : Fin n → ℤ) (hc : elem v = fun i ↦ (c i : K))
    (hd : MvPolynomial.aeval c (discPoly n) % 8 = 5) (hn : Even n) :
    Odd (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card := by
  have hs := sign_of_discriminant_five v σ c hσ hc hd
  have hsupport : σ.support = Finset.univ := by ext i; simp [hfix]
  rw [sign_of_cycleType, sum_cycleType, hsupport, Finset.card_univ, Fintype.card_fin,
    card_cycles_eq_card_minpolys v hv σ hσ hfix,
    minpolys_eq_factors f hf v hr ha hsp] at hs
  have hh : Odd (n + (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card) :=
    (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤˣ) ≠ 1)).mp hs
  exact (Nat.odd_add'.mp hh).mpr hn

theorem swan_odd_no_linear_factors (f : Polynomial ℤ) (hf : f.Monic)
    (hn : Even f.natDegree) (hd : integralDisc f % 8 = 5)
    (h0 : (f.map (Int.castRingHom (ZMod 2))).eval 0 ≠ 0)
    (h1 : (f.map (Int.castRingHom (ZMod 2))).eval 1 ≠ 0) :
    Odd (UniqueFactorizationMonoid.normalizedFactors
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
  have hvinj := injective_of_discriminant_five v (coeffVector f) hc hd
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
  exact factor_odd_of_root_data bar hbar.ne_zero v hvinj σ hσ hfix hr ha
    (Polynomial.SplittingField.splits bar) (coeffVector f) hc hd hn


theorem squarefree_of_discriminant_residue (f : Polynomial ℤ) (hf : f.Monic)
    (hd : integralDisc f%8=1 ∨ integralDisc f%8=5) :
    Squarefree (f.map (Int.castRingHom (ZMod 2))) := by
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
  have hvinj : Function.Injective v := hd.elim
    (injective_of_discriminant_residue v (coeffVector f) hc)
    (injective_of_discriminant_five v (coeffVector f) hc)
  have hnodup : (f.map (Int.castRingHom K)).roots.Nodup := by
    rw [← hv]
    exact Multiset.Nodup.map hvinj Finset.univ.nodup
  have hsep := (Polynomial.nodup_roots_iff_of_splits (hf.map _).ne_zero hsp).mp hnodup
  rw [← hmap] at hsep
  exact ((Polynomial.separable_map (algebraMap (ZMod 2) K)).mp hsep).squarefree

end Swan


namespace A335379
open Polynomial Finset

noncomputable def T (R : Type*) [CommRing R] (a b : ℕ) : Polynomial R :=
  X^a * (X+1)^b

theorem T_monic (R : Type*) [CommRing R] [Nontrivial R] (a b : ℕ) :
    (T R a b).Monic := (monic_X_pow a).mul ((monic_X_add_C 1).pow b)

theorem T_degree (R : Type*) [CommRing R] [Nontrivial R] (a b : ℕ) :
    (T R a b).natDegree = a+b := by
  unfold T
  rw [show (X+1 : Polynomial R) = X+C 1 by simp only [map_one]]
  rw [(monic_X_pow a).natDegree_mul ((monic_X_add_C 1).pow b), natDegree_X_pow,
    (monic_X_add_C 1).natDegree_pow, natDegree_X_add_C, mul_one]

theorem T_derivative (R : Type*) [CommRing R] (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (T R a b).derivative = X^(a-1)*(X+1)^(b-1)*(C (a+b : R)*X+C (a : R)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simp only [T, derivative_mul, derivative_pow, derivative_X, derivative_add,
    derivative_one, add_zero, mul_one, Nat.succ_sub_one]
  simp only [pow_succ, Nat.cast_succ, map_add, map_natCast, map_one]
  ring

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

theorem res_mul {K : Type*} [Field K] (f g h : Polynomial K)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    f.resultant (g*h) = f.resultant g * f.resultant h := by
  rw [natDegree_mul hg hh]
  exact resultant_mul_right _ _ _ _ le_rfl

theorem res_pow {K : Type*} [Field K] (f g : Polynomial K) (hg : g ≠ 0) (m : ℕ) :
    f.resultant (g^m) = (f.resultant g)^m := by
  exact resultant_pow_right _ _ _ _ le_rfl (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg))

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

end A335379


namespace MersenneGeometricParity
open Polynomial Finset
open A335379

noncomputable def G (R : Type*) [CommRing R] (m : ℕ) : Polynomial R :=
  ∑ i ∈ Finset.range (m+1), X^i

theorem G_monic (R : Type*) [CommRing R] (m : ℕ) : (G R m).Monic :=
  monic_geom_sum_X (by omega)

theorem G_degree (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    (G R m).natDegree = m := by
  induction m with
  | zero => simp [G]
  | succ m ih =>
    have he : G R (m+1) = G R m + X^(m+1) := by simp [G, Finset.sum_range_succ]
    rw [he, natDegree_add_eq_right_of_natDegree_lt (by rw [ih, natDegree_X_pow]; omega),
      natDegree_X_pow]

theorem G_eval_zero (R : Type*) [CommRing R] (m : ℕ) : (G R m).eval 0 = 1 := by
  simp [G, eval_finsetSum]

theorem G_eval_one (R : Type*) [CommRing R] (m : ℕ) : (G R m).eval 1 = (m+1 : R) := by
  simp [G, eval_finsetSum]

theorem G_identity (R : Type*) [CommRing R] (m : ℕ) :
    (X-1) * G R m = X^(m+1)-1 := by
  simpa only [G] using mul_geom_sum (X : Polynomial R) (m+1)

theorem G_derivative_identity (R : Type*) [CommRing R] (m : ℕ) :
    (X-1) * (G R m).derivative = C (m+1 : R)*X^m-G R m := by
  have h := congrArg Polynomial.derivative (G_identity R m)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_one,
    sub_zero, one_mul, derivative_pow, Nat.add_sub_cancel, mul_one] at h
  simpa only [Nat.cast_add, Nat.cast_one] using eq_sub_of_add_eq' h

theorem G_resultant_derivative (K : Type*) [Field K] [CharZero K]
    (m : ℕ) (hm : 0 < m) (he : Even m) :
    (G K m).resultant (G K m).derivative = (m+1 : K)^(m-1) := by
  have hp : (G K m).natDegree ≤ m := (G_degree K m).le
  have hs : (-1 : K)^m = 1 := he.neg_one_pow
  have hlin : (G K m).resultant (X-1) m 1 = (m+1 : K) := by
    have hh := resultant_X_sub_C_right (G K m) m (1 : K) hp
    rw [map_one] at hh
    simpa only [map_one, G_eval_one, hs, one_mul] using hh
  have hpow : (G K m).resultant (C (m+1 : K)*X^m) m m = (m+1 : K)^m := by
    rw [resultant_C_mul_right, resultant_X_pow_right _ _ _ hp]
    simp [coeff_zero_eq_eval_zero, G_eval_zero, pow_mul, hs]
  have hsub : (G K m).resultant (C (m+1 : K)*X^m-G K m) m m = (m+1 : K)^m := by
    rw [show C (m+1 : K)*X^m-G K m = C (m+1 : K)*X^m+G K m*(-1) by ring,
      resultant_add_mul_right _ _ (-1) m m (by simp) hp, hpow]
  have hd : (G K m).derivative.natDegree = m-1 := by rw [natDegree_derivative, G_degree]
  have hh := resultant_mul_right (G K m) (X-1) (G K m).derivative m hp
  rw [G_derivative_identity, hd,
    show (X-1 : Polynomial K).natDegree = 1 by compute_degree!, hlin] at hh
  rw [show 1+(m-1)=m by omega, hsub] at hh
  rw [G_degree, hd]
  apply mul_left_cancel₀ (by exact_mod_cast (show m+1 ≠ 0 by omega) : (m+1 : K) ≠ 0)
  rw [← hh]
  simpa only [Nat.sub_add_cancel hm] using pow_succ' (m+1 : K) (m-1)

noncomputable def U (R : Type*) [CommRing R] (a b : ℕ) : Polynomial R := T R a b + 1

theorem U_degree (R : Type*) [CommRing R] [Nontrivial R] (a b : ℕ) :
    (U R a b).natDegree = a+b := by
  rw [U, ← map_one C, natDegree_add_C, T_degree]

theorem U_monic (R : Type*) [CommRing R] [Nontrivial R] (a b : ℕ) (hab : 0 < a+b) :
    (U R a b).Monic := by
  apply (T_monic R a b).add_of_left
  rw [degree_one]
  exact natDegree_pos_iff_degree_pos.mp (by rw [T_degree]; exact hab)

noncomputable def F (R : Type*) [CommRing R] (m a b : ℕ) : Polynomial R :=
  (G R m).comp (U R a b)

theorem F_monic (R : Type*) [CommRing R] [Nontrivial R] (m a b : ℕ) (hab : 0 < a+b) :
    (F R m a b).Monic :=
  (G_monic R m).comp (U_monic R a b hab) (by rw [U_degree]; omega)

theorem F_degree (R : Type*) [CommRing R] [IsDomain R] (m a b : ℕ) :
    (F R m a b).natDegree = m*(a+b) := by rw [F, natDegree_comp, G_degree, U_degree]

theorem F_eval_zero (R : Type*) [CommRing R] (m a b : ℕ) (ha : 0 < a) :
    (F R m a b).eval 0 = (m+1 : R) := by
  simp only [F, eval_comp]
  rw [show (U R a b).eval 0 = 1 by simp [U, T, ha.ne'], G_eval_one]

theorem F_eval_neg_one (R : Type*) [CommRing R] (m a b : ℕ) (hb : 0 < b) :
    (F R m a b).eval (-1) = (m+1 : R) := by
  simp only [F, eval_comp]
  rw [show (U R a b).eval (-1) = 1 by simp [U, T, hb.ne'], G_eval_one]

noncomputable def D {R : Type*} [CommRing R] (m : ℕ) (A B : R) : R :=
  ∑ i ∈ Finset.range (m+1), (A+B)^i * B^(m-i)

theorem D_eval {K : Type*} [Field K] (m : ℕ) (A B : K) (hB : B ≠ 0) :
    B^m * (G K m).eval ((A+B)/B) = D m A B := by
  simp only [G, D, eval_finsetSum, eval_pow, eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  rw [div_pow, ← mul_div_assoc]
  apply (div_eq_iff (pow_ne_zero i hB)).2
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi']
  ring

theorem F_resultant_linear (K : Type*) [Field K] [CharZero K]
    (m a b : ℕ) (he : Even m) (hab : 0 < a+b) :
    (F K m a b).resultant (C (a+b : K)*X+C (a : K)) =
      D m ((-1 : K)^a * (a : K)^a * (b : K)^b) ((a+b : K)^(a+b)) := by
  have hn : (a+b : K) ≠ 0 := by exact_mod_cast hab.ne'
  have hl : C (a+b : K)*X+C (a : K) =
      C (a+b : K)*(X-C (-(a : K)/(a+b : K))) := by
    rw [mul_sub, ← C_mul]
    field_simp
    simp only [map_neg, sub_neg_eq_add]
  have hd : (C (a+b : K)*X+C (a : K)).natDegree = 1 := by compute_degree!; omega
  rw [F_degree, hd, hl, resultant_C_mul_right,
    resultant_X_sub_C_right _ _ _ (by rw [F_degree]), (he.mul_right (a+b)).neg_one_pow,
    one_mul, F, eval_comp]
  have hu : (U K a b).eval (-(a : K)/(a+b : K)) =
      (((-1 : K)^a * (a : K)^a * (b : K)^b)+(a+b : K)^(a+b))/(a+b : K)^(a+b) := by
    rw [U, eval_add, eval_one, T_eval_critical K a b hab, div_add_one (pow_ne_zero _ hn)]
  rw [hu, show (a+b : K)^(m*(a+b)) = ((a+b : K)^(a+b))^m by
    rw [← pow_mul, Nat.mul_comm], D_eval _ _ _ (pow_ne_zero _ hn)]

theorem F_resultant_T_derivative (K : Type*) [Field K] [CharZero K]
    (m a b : ℕ) (he : Even m) (ha : 0 < a) (hb : 0 < b) :
    (F K m a b).resultant (T K a b).derivative =
      (m+1 : K)^(a-1+b-1) *
      D m ((-1 : K)^a * (a : K)^a * (b : K)^b) ((a+b : K)^(a+b)) := by
  have hab : 0 < a+b := by omega
  have hn : (a+b : K) ≠ 0 := by exact_mod_cast hab.ne'
  have hx : (X : Polynomial K) ≠ 0 := X_ne_zero
  have hx1 : (X+1 : Polynomial K) ≠ 0 := (monic_X_add_C (1 : K)).ne_zero
  have hlin : (C (a+b : K)*X+C (a : K) : Polynomial K) ≠ 0 := by
    have hd : (C (a+b : K)*X+C (a : K)).natDegree = 1 := by compute_degree!; omega
    exact ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hxval : (F K m a b).resultant X = (m+1 : K) := by
    have hh := resultant_X_pow_right (F K m a b) (m*(a+b)) 1 (by rw [F_degree])
    rw [coeff_zero_eq_eval_zero, F_eval_zero K m a b ha] at hh
    rw [pow_one (X : Polynomial K)] at hh
    simpa only [F_degree, natDegree_X, pow_one, (he.mul_right (a+b)).neg_one_pow,
      mul_one, one_mul] using hh
  have hx1val : (F K m a b).resultant (X+1) = (m+1 : K) := by
    have hh := resultant_X_add_C_right (F K m a b) (m*(a+b)) (1 : K) (by rw [F_degree])
    rw [map_one, F_eval_neg_one K m a b hb, (he.mul_right (a+b)).neg_one_pow, one_mul] at hh
    simpa only [F_degree, show (X+1 : Polynomial K).natDegree = 1 by compute_degree!] using hh
  rw [T_derivative K a b ha hb,
    res_mul _ _ _ (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hx1)) hlin,
    res_mul _ _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hx1), res_pow _ _ hx, res_pow _ _ hx1,
    hxval, hx1val, F_resultant_linear K m a b he hab, ← pow_add,
    show a-1+(b-1)=a-1+b-1 by omega]

theorem F_resultant_derivative (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (m a b : ℕ) (hm : 1 < m) (he : Even m) (ha : 0 < a) (hb : 0 < b) :
    (F K m a b).resultant (F K m a b).derivative =
      (m+1 : K)^(m*(a+b)-2) *
      D m ((-1 : K)^a * (a : K)^a * (b : K)^b) ((a+b : K)^(a+b)) := by
  have hab : 0 < a+b := by omega
  have hd : (G K m).derivative.natDegree = m-1 := by rw [natDegree_derivative, G_degree]
  have hout : ((G K m).derivative.comp (U K a b)) ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [natDegree_comp, hd, U_degree]
    exact Nat.mul_pos (by omega) hab
  have hin : (T K a b).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [T_degree]; omega)
  have hder : (F K m a b).derivative =
      (G K m).derivative.comp (U K a b) * (T K a b).derivative := by
    simp only [F, derivative_comp, U, derivative_add, derivative_one, add_zero, mul_comm]
  have houtval : (F K m a b).resultant ((G K m).derivative.comp (U K a b)) =
      (m+1 : K)^((m-1)*(a+b)) := by
    rw [F, Swan.resultant_comp_monic _ _ _ (G_monic K m) (U_monic K a b hab)
      (by rw [U_degree]; exact hab), G_resultant_derivative K m (by omega) he,
      U_degree, ← pow_mul]
  rw [hder, res_mul _ _ _ hout hin, houtval,
    F_resultant_T_derivative K m a b he ha hb, ← mul_assoc, ← pow_add]
  congr 2
  rw [Nat.sub_mul, one_mul]
  have hmn : a+b ≤ m*(a+b) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem F_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m a b : ℕ) :
    (F R m a b).map φ = F S m a b := by
  simp [F, G, U, T, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_sum]

theorem F_integralDisc (m a b : ℕ) (hm : 1 < m) (he : Even m) (ha : 0 < a) (hb : 0 < b) :
    Swan.integralDisc (F ℤ m a b) =
      (-1 : ℤ)^((m*(a+b))*(m*(a+b)-1)/2) * (m+1)^(m*(a+b)-2) *
      D m ((-1 : ℤ)^a * (a : ℤ)^a * (b : ℤ)^b) ((a+b : ℤ)^(a+b)) := by
  have hab : 0 < a+b := by omega
  rw [Swan.integralDisc_eq_signed_resultant _ (F_monic ℤ m a b hab), F_degree]
  have hd : (F ℤ m a b).derivative.natDegree = m*(a+b)-1 := by
    rw [natDegree_derivative, F_degree]
  rw [← hd]
  let K := AlgebraicClosure ℚ
  have hd0 : (F K m a b).natDegree = (F ℤ m a b).natDegree := by rw [F_degree, F_degree]
  have hd1 : (F K m a b).derivative.natDegree = (F ℤ m a b).derivative.natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hd0]
  have hr := Polynomial.resultant_map_map (F ℤ m a b) (F ℤ m a b).derivative
    (F ℤ m a b).natDegree (F ℤ m a b).derivative.natDegree (Int.castRingHom K)
  rw [← Polynomial.derivative_map, F_map, ← hd0, ← hd1,
    F_resultant_derivative K m a b hm he ha hb] at hr
  rw [hd0, hd1] at hr
  simp only [Int.coe_castRingHom] at hr
  apply Int.cast_injective (α := K)
  rw [Int.cast_mul (α := K), Int.cast_mul (α := K), Int.cast_mul (α := K)]
  rw [← F_degree ℤ m a b, ← hr]
  dsimp only [K]
  simp only [D, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_sum, F_degree]
  ring

theorem D_zero_left {R : Type*} [CommRing R] (m : ℕ) (B : R) :
    D m 0 B = (m+1 : R)*B^m := by
  unfold D
  simp only [zero_add]
  have hh : ∀ i ∈ Finset.range (m+1), B^i*B^(m-i)=B^m := by
    intro i hi
    rw [← pow_add, Nat.add_sub_of_le (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)]
  simp only [Finset.sum_congr rfl hh, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

theorem D_zero_right {R : Type*} [CommRing R] (m : ℕ) (A : R) : D m A 0 = A^m := by
  unfold D
  rw [Finset.sum_eq_single m]
  · simp
  · intro i hi him
    have hi' : i < m := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow (show m-i ≠ 0 by omega)]
  · simp

theorem sign_degree {R : Type*} [CommRing R] (m n : ℕ) (hm : m % 8 = 6) (hn : 0 < n) :
    (-1 : R)^((m*n)*(m*n-1)/2) = (-1 : R)^n := by
  have hm2 : m = 2*(m/2) := by omega
  have hhalf : (m/2)%2 = 1 := by omega
  have hprod : (m*n-1)%2 = 1 := by
    have hmod : (m*n)%2 = 0 := by
      rw [Nat.mul_mod, show m%2=0 by omega]
      simp
    have hpos : 0 < m*n := Nat.mul_pos (by omega) hn
    omega
  have hdiv : (m*n)*(m*n-1)/2 = ((m/2)*n)*(m*n-1) := by
    conv_lhs => lhs; lhs; lhs; rw [hm2]
    rw [show (2*(m/2)*n)*(m*n-1) = (((m/2)*n)*(m*n-1))*2 by ring,
      Nat.mul_div_cancel]
    norm_num
  rw [neg_one_pow_eq_pow_mod_two, hdiv]
  simp only [Nat.mul_mod, hhalf, hprod, one_mul, mul_one, Nat.mod_mod]
  rw [← neg_one_pow_eq_pow_mod_two]

theorem exponent_even (m n : ℕ) (he : Even m) : Even (m*n-2) := by
  rw [Nat.even_iff]
  have hh : (m*n)%2 = 0 := Nat.even_iff.mp (he.mul_right n)
  omega

theorem even_power_of_square_one {R : Type*} [Monoid R] {x : R} (hx : x^2=1)
    (m : ℕ) (hm : Even m) : x^m=1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [show k+k=2*k by omega, pow_mul, hx, one_pow]

theorem F_disc_mod_eight (m a b : ℕ) (hm : m%8=6) (ha : 0 < a) (hb : 0 < b)
    (hn : 2 < a+b) (ha2 : a≠2) (hb2 : b≠2) (hne : ¬(Even a ∧ Even b)) :
    Swan.integralDisc (F ℤ m a b) % 8 = 1 := by
  have he : Even m := Nat.even_iff.mpr (by omega)
  have hr : (m+1 : ZMod 8) = -1 := by
    have hh : ((m+1 : ℕ) : ZMod 8) = (7 : ℕ) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      show (7 : ZMod 8) = -1 by decide] using hh
  have hpref : (m+1 : ZMod 8)^(m*(a+b)-2) = 1 := by
    rw [hr]
    exact (exponent_even m (a+b) he).neg_one_pow
  have hsign : (-1 : ZMod 8)^((m*(a+b))*(m*(a+b)-1)/2) = (-1 : ZMod 8)^(a+b) :=
    sign_degree m (a+b) hm (by omega)
  have hh : (-1 : ZMod 8)^(a+b) *
      D m ((-1 : ZMod 8)^a * (a : ZMod 8)^a * (b : ZMod 8)^b)
        ((a+b : ZMod 8)^(a+b)) = 1 := by
    by_cases hea : Even a
    · have hob : Odd b := Nat.not_even_iff_odd.mp (fun h ↦ hne ⟨hea,h⟩)
      have hodd : Odd (a+b) := hea.add_odd hob
      have hz := even_power_eight a hea (by have := Nat.even_iff.mp hea; omega)
      have hsq := sq_pow_of_sq_one (odd_square_eight (a+b) hodd) (a+b)
      have hp := even_power_of_square_one hsq m he
      rw [hz, mul_zero, zero_mul, D_zero_left, hodd.neg_one_pow]
      rw [show ((a+b : ZMod 8)^(a+b))^m=1 by simpa only [Nat.cast_add] using hp, hr]
      norm_num
    · have hoa : Odd a := Nat.not_even_iff_odd.mp hea
      by_cases heb : Even b
      · have hodd : Odd (a+b) := hoa.add_even heb
        have hz := even_power_eight b heb (by have := Nat.even_iff.mp heb; omega)
        have hsq := sq_pow_of_sq_one (odd_square_eight (a+b) hodd) (a+b)
        have hp := even_power_of_square_one hsq m he
        rw [hz, mul_zero, D_zero_left, hodd.neg_one_pow]
        rw [show ((a+b : ZMod 8)^(a+b))^m=1 by simpa only [Nat.cast_add] using hp, hr]
        norm_num
      · have hob : Odd b := Nat.not_even_iff_odd.mp heb
        have hsum : Even (a+b) := hoa.add_odd hob
        have hz := even_power_eight (a+b) hsum (by omega)
        have hsq : ((-1 : ZMod 8)^a*(a : ZMod 8)^a*(b : ZMod 8)^b)^2=1 := by
          rw [mul_pow, mul_pow,
            sq_pow_of_sq_one (by norm_num : (-1 : ZMod 8)^2=1) a,
            sq_pow_of_sq_one (odd_square_eight a hoa) a,
            sq_pow_of_sq_one (odd_square_eight b hob) b]
          simp
        rw [show (a+b : ZMod 8)^(a+b)=0 by simpa only [Nat.cast_add] using hz,
          D_zero_right, hsum.neg_one_pow, one_mul]
        exact even_power_of_square_one hsq m he
  have hc : (Swan.integralDisc (F ℤ m a b) : ZMod 8)=1 := by
    rw [F_integralDisc m a b (by omega) he ha hb]
    unfold D
    push_cast
    rw [hsign, hpref, mul_one]
    exact hh
  have hmod := (ZMod.intCast_eq_intCast_iff' (Swan.integralDisc (F ℤ m a b)) 1 8).mp hc
  simpa using hmod

noncomputable def omega (P : (ZMod 2)[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors P).toFinset.card

theorem irreducible_not_both_even (a b : ℕ)
    (hirr : Irreducible (U (ZMod 2) a b)) : ¬(Even a ∧ Even b) := by
  rintro ⟨⟨c,rfl⟩,⟨d,rfl⟩⟩
  have hs : U (ZMod 2) (c+c) (d+d)=(T (ZMod 2) c d+1)^2 := by
    simp only [U,T,pow_add,mul_pow,CharTwo.add_sq,one_pow]
    ring
  rw [hs] at hirr
  exact not_irreducible_pow (by decide : (2 : ℕ) ≠ 1) hirr

theorem even_factors (m a b : ℕ) (hm : m%8=6) (ha : 0 < a) (hb : 0 < b)
    (hn : 2 < a+b) (ha2 : a≠2) (hb2 : b≠2)
    (hirr : Irreducible (U (ZMod 2) a b)) : Even (omega (F (ZMod 2) m a b)) := by
  have he : Even m := Nat.even_iff.mpr (by omega)
  have hr : (m+1 : ZMod 2)=1 := by
    have hh : ((m+1 : ℕ) : ZMod 2)=(1 : ℕ) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hd := F_disc_mod_eight m a b hm ha hb hn ha2 hb2 (irreducible_not_both_even a b hirr)
  have hs := Swan.swan_no_linear_factors (F ℤ m a b) (F_monic ℤ m a b (by omega))
    (by rw [F_degree]; exact he.mul_right (a+b)) hd
    (by rw [F_map,F_eval_zero (ZMod 2) m a b ha,hr]; exact one_ne_zero)
    (by rw [F_map,← show (-1 : ZMod 2)=1 by decide,F_eval_neg_one (ZMod 2) m a b hb,hr]
        exact one_ne_zero)
  simpa only [omega,F_map] using hs

open Classical in
noncomputable def count (r n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n-1)).filter (fun k ↦ Irreducible (U (ZMod 2) k (n-k)) ∧
    Odd (omega (∑ i ∈ Finset.range r, (U (ZMod 2) k (n-k))^i)))).card

theorem bound (r n : ℕ) (hr : r%8=7) (hn : 2 ≤ n) : count r n ≤ 2 := by
  classical
  by_cases htwo : n=2
  · subst n
    exact (Finset.card_filter_le _ _).trans (by decide)
  have hm : (r-1)%8=6 := by omega
  have hlarge : 2 < n := by omega
  unfold count
  apply le_trans (Finset.card_le_card (t := {2,n-2}) ?_)
  · simpa using Finset.card_insert_le 2 ({n-2} : Finset ℕ)
  intro k hk
  obtain ⟨hki,hirr,hodd⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk1,hkn⟩ := Finset.mem_Icc.mp hki
  by_contra hnot
  have hpair : k≠2 ∧ k≠n-2 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hnot
  have he := even_factors (r-1) k (n-k) hm (by omega) (by omega)
    (by omega) hpair.1 (by omega) hirr
  have hf : F (ZMod 2) (r-1) k (n-k) = ∑ i ∈ Finset.range r, (U (ZMod 2) k (n-k))^i := by
    simp [F,G,Polynomial.sum_comp,Nat.sub_add_cancel (show 1 ≤ r by omega)]
  rw [hf] at he
  obtain ⟨u,hu⟩ := he
  obtain ⟨v,hv⟩ := hodd
  omega

end MersenneGeometricParity



namespace MersenneGeometricParity
open Polynomial Finset A335379

theorem D_succ {R : Type*} [CommRing R] (m : ℕ) (A B : R) :
    D (m+1) A B = B^(m+1) + (A+B)*D m A B := by
  unfold D
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero]
  rw [Finset.mul_sum]
  conv_rhs => rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.add_sub_add_right, pow_succ]
  ring

theorem D_even_units {R : Type*} [CommRing R] (k : ℕ) (A B : R)
    (hB : B^2=1) (hC : (A+B)^2=1) :
    D (2*k) A B = 1 + (k : R)*(1+(A+B)*B) := by
  induction k with
  | zero => simp [D]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, D_succ, D_succ, ih]
    have hp : B^(2*k)=1 := by rw [pow_mul,hB,one_pow]
    rw [pow_succ, pow_succ, hp, one_mul]
    push_cast
    calc
      _ = B^2 + (A+B)*B + (A+B)^2*(1+(k : R)*(1+(A+B)*B)) := by ring
      _ = _ := by rw [hB,hC]; ring

theorem D_zero_square {R : Type*} [CommRing R] (m : ℕ) (A B : R)
    (hm : 0 < m) (hB : B^2=0) :
    D m A B = (A+B)^m + (A+B)^(m-1)*B := by
  unfold D
  have hsplit : Finset.range (m+1) = insert m (insert (m-1) (Finset.range (m-1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have hz : ∑ i ∈ Finset.range (m-1), (A+B)^i*B^(m-i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : 2 ≤ m-i := by have := Finset.mem_range.mp hi; omega
    rw [show m-i=2+(m-i-2) by omega,pow_add,hB,zero_mul,mul_zero]
  rw [hz]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_sub_self (by omega : 1 ≤ m),
    pow_one, add_zero]

theorem sign_degree_even {R : Type*} [CommRing R] (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    (-1 : R)^((2*k*n)*(2*k*n-1)/2) = (-1 : R)^(k*n) := by
  have hprod : (2*k*n-1)%2=1 := by
    have hp : 0 < 2*k*n := Nat.mul_pos (Nat.mul_pos (by decide) hk) hn
    have he : (2*k*n)%2=0 := by simp [Nat.mul_mod]
    omega
  have hd : (2*k*n)*(2*k*n-1)/2 = (k*n)*(2*k*n-1) := by
    rw [show (2*k*n)*(2*k*n-1) = ((k*n)*(2*k*n-1))*2 by ring,
      Nat.mul_div_cancel]
    norm_num
  rw [neg_one_pow_eq_pow_mod_two,hd,Nat.mul_mod,hprod,mul_one,Nat.mod_mod,
    ← neg_one_pow_eq_pow_mod_two]

theorem critical_odd_sum (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : Odd (a+b)) :
    (-1 : ZMod 8)^a * (a : ZMod 8)^a * (b : ZMod 8)^b =
      if a=2 ∨ b=2 then 4 else 0 := by
  have hfour : ∀ x : ZMod 8, x^2=1 → 4*x=4 := by decide
  have hnegfour : ∀ x : ZMod 8, x^2=1 → -x*4=4 := by decide
  by_cases hea : Even a
  · have hob : Odd b := (Nat.odd_add'.mp hn).mpr hea
    have hb2 : b≠2 := by have := Nat.odd_iff.mp hob; omega
    by_cases ha2 : a=2
    · subst a
      simp only [ite_true, true_or, OfNat.ofNat_ne_zero, pow_two, neg_one_sq, one_mul]
      norm_num only [Nat.cast_ofNat]
      exact hfour _ (sq_pow_of_sq_one (odd_square_eight b hob) b)
    · rw [even_power_eight a hea (by have := Nat.even_iff.mp hea; omega),mul_zero,zero_mul,
        if_neg (by tauto)]
  · have hoa : Odd a := Nat.not_even_iff_odd.mp hea
    have heb : Even b := (Nat.odd_add.mp hn).mp hoa
    have ha2 : a≠2 := by have := Nat.odd_iff.mp hoa; omega
    by_cases hb2 : b=2
    · subst b
      rw [if_pos (Or.inr rfl),hoa.neg_one_pow]
      norm_num only [Nat.cast_ofNat, pow_two, neg_one_mul]
      exact hnegfour _ (sq_pow_of_sq_one (odd_square_eight a hoa) a)
    · rw [even_power_eight b heb (by have := Nat.even_iff.mp heb; omega),mul_zero,
        if_neg (by tauto)]

theorem full_residue (k a b : ℕ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hne : ¬(Even a ∧ Even b)) :
    (Swan.integralDisc (F ℤ (2*k) a b) : ZMod 8) =
      if a+b=2 then 5 else if Even (a+b) then 1 else
        (-1 : ZMod 8)^k * (1+(k : ZMod 8)*(2+if a=2 ∨ b=2 then 4 else 0)) := by
  have hsum : 0 < a+b := by omega
  have he : Even (2*k) := even_two_mul k
  have hpref : (2*k+1 : ZMod 8)^((2*k)*(a+b)-2)=1 := by
    apply even_power_of_square_one _ _ (exponent_even (2*k) (a+b) he)
    exact_mod_cast odd_square_eight (2*k+1) (odd_two_mul_add_one k)
  rw [F_integralDisc (2*k) a b (by omega) he ha hb]
  simp only [D, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    Int.cast_sum, Int.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  change (-1 : ZMod 8)^((2*k*(a+b))*(2*k*(a+b)-1)/2) *
    (2*k+1)^((2*k)*(a+b)-2) *
    D (2*k) ((-1 : ZMod 8)^a*(a : ZMod 8)^a*(b : ZMod 8)^b)
      ((a+b : ZMod 8)^(a+b)) = _
  rw [hpref, mul_one,sign_degree_even k (a+b) hk hsum]
  by_cases hn2 : a+b=2
  · have ha1 : a=1 := by omega
    have hb1 : b=1 := by omega
    subst a; subst b
    rw [show (-1 : ZMod 8)^(k*(1+1))=1 by
      exact (Even.mul_left (by decide : Even (1+1)) k).neg_one_pow,one_mul]
    norm_num only [Nat.cast_one, pow_one, mul_one, Nat.reduceAdd, Nat.one_add, ite_true]
    have hp3 : (3 : ZMod 8)^(2*k)=1 := by
      rw [pow_mul, show (3 : ZMod 8)^2=1 by decide,one_pow]
    have hp3odd : (3 : ZMod 8)^(2*k-1)=3 := by
      have h : 2*k-1=2*(k-1)+1 := by omega
      rw [h,pow_succ,pow_mul,show (3 : ZMod 8)^2=1 by decide,one_pow,one_mul]
    rw [D_zero_square (2*k) (-1 : ZMod 8) 4 (by omega) (by decide)]
    norm_num only [show (-1+4 : ZMod 8)=3 by decide]
    rw [hp3,hp3odd]
    decide
  · rw [if_neg hn2]
    by_cases hn : Even (a+b)
    · rw [if_pos hn]
      have hoa : Odd a := Nat.not_even_iff_odd.mp (fun hea ↦
        hne ⟨hea,(Nat.even_add.mp hn).mp hea⟩)
      have hob : Odd b := by
        apply Nat.odd_iff.mpr
        have := Nat.odd_iff.mp hoa
        have := Nat.even_iff.mp hn
        omega
      have hz := even_power_eight (a+b) hn (by omega)
      have hA : ((-1 : ZMod 8)^a * (a : ZMod 8)^a * (b : ZMod 8)^b)^2=1 := by
        rw [mul_pow,mul_pow,sq_pow_of_sq_one (by norm_num : (-1 : ZMod 8)^2=1) a,
          sq_pow_of_sq_one (odd_square_eight a hoa) a,
          sq_pow_of_sq_one (odd_square_eight b hob) b]
        simp
      rw [show (a+b : ZMod 8)^(a+b)=0 by simpa only [Nat.cast_add] using hz,
        D_zero_right, (hn.mul_left k).neg_one_pow,one_mul]
      exact even_power_of_square_one hA (2*k) he
    · rw [if_neg hn]
      have ho : Odd (a+b) := Nat.not_even_iff_odd.mp hn
      rw [critical_odd_sum a b ha hb ho, pow_mul, pow_right_comm, ho.neg_one_pow]
      have hB : ((a+b : ZMod 8)^(a+b))^2=1 := by
        simpa only [Nat.cast_add] using sq_pow_of_sq_one (odd_square_eight (a+b) ho) (a+b)
      split_ifs with hh
      · have hC : (4+(a+b : ZMod 8)^(a+b))^2=1 := by
          exact (by decide : ∀ x : ZMod 8, x^2=1 → (4+x)^2=1) _ hB
        rw [D_even_units k 4 _ hB hC]
        have hc : (4+(a+b : ZMod 8)^(a+b))*(a+b : ZMod 8)^(a+b)=5 :=
          (by decide : ∀ x : ZMod 8, x^2=1 → (4+x)*x=5) _ hB
        rw [hc]
        norm_num
      · rw [D_even_units k 0 _ hB (by simpa using hB)]
        rw [zero_add, ← pow_two,hB]
        norm_num

def oddCondition (k a b : ℕ) : Prop := a+b=2 ∨ (Odd (a+b) ∧
  ((k%4=1 ∧ ¬(a=2 ∨ b=2)) ∨ k%4=2 ∨ (k%4=3 ∧ (a=2 ∨ b=2))))

open Classical in
theorem residue_classification (k a b : ℕ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hne : ¬(Even a ∧ Even b)) :
    (Swan.integralDisc (F ℤ (2*k) a b) : ZMod 8) =
      if oddCondition k a b then 5 else 1 := by
  classical
  rw [full_residue k a b hk ha hb hne]
  by_cases hn2 : a+b=2
  · simp [oddCondition,hn2]
  · rw [if_neg hn2]
    by_cases hn : Even (a+b)
    · have ho : ¬Odd (a+b) := Nat.not_odd_iff_even.mpr hn
      simp [oddCondition,hn2,hn,ho]
    · have ho : Odd (a+b) := Nat.not_even_iff_odd.mp hn
      rw [if_neg hn]
      have hpow : (-1 : ZMod 8)^k = (-1 : ZMod 8)^(k%8) := by
        rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k%8)]
        congr 1
        omega
      have hcast : (k : ZMod 8) = ((k%8 : ℕ) : ZMod 8) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
      rw [hpow,hcast]
      have hmod : k%4=(k%8)%4 := by omega
      have hk8 := Nat.mod_lt k (by decide : (0 : ℕ)<8)
      by_cases hex : a=2 ∨ b=2 <;>
        interval_cases hh : k%8 <;>
          norm_num [oddCondition,hn2,ho,hex,hmod,hh] <;> decide

theorem full_parity (k a b : ℕ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hne : ¬(Even a ∧ Even b)) :
    Odd (omega (F (ZMod 2) (2*k) a b)) ↔ oddCondition k a b := by
  classical
  have hmonic := F_monic ℤ (2*k) a b (by omega)
  have hdegree : Even (F ℤ (2*k) a b).natDegree := by
    rw [F_degree]
    exact (even_two_mul k).mul_right (a+b)
  have hr : ((2*k : ℕ) : ZMod 2)+1=1 := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,show (2 : ZMod 2)=0 by decide,zero_mul,zero_add]
  have h0 : ((F ℤ (2*k) a b).map (Int.castRingHom (ZMod 2))).eval 0 ≠ 0 := by
    rw [F_map,F_eval_zero (ZMod 2) (2*k) a b ha,hr]
    exact one_ne_zero
  have h1 : ((F ℤ (2*k) a b).map (Int.castRingHom (ZMod 2))).eval 1 ≠ 0 := by
    rw [F_map,← show (-1 : ZMod 2)=1 by decide,F_eval_neg_one (ZMod 2) (2*k) a b hb,hr]
    exact one_ne_zero
  have hd := residue_classification k a b hk ha hb hne
  by_cases hc : oddCondition k a b
  · rw [if_pos hc] at hd
    have hmod : Swan.integralDisc (F ℤ (2*k) a b)%8=5 := by
      have hh := (ZMod.intCast_eq_intCast_iff' (Swan.integralDisc (F ℤ (2*k) a b)) 5 8).mp hd
      simpa using hh
    have hh := Swan.swan_odd_no_linear_factors _ hmonic hdegree hmod h0 h1
    have hodd : Odd (omega (F (ZMod 2) (2*k) a b)) := by simpa only [omega,F_map] using hh
    exact iff_of_true hodd hc
  · rw [if_neg hc] at hd
    have hmod : Swan.integralDisc (F ℤ (2*k) a b)%8=1 := by
      have hh := (ZMod.intCast_eq_intCast_iff' (Swan.integralDisc (F ℤ (2*k) a b)) 1 8).mp hd
      simpa using hh
    have hh := Swan.swan_no_linear_factors _ hmonic hdegree hmod h0 h1
    have heven : Even (omega (F (ZMod 2) (2*k) a b)) := by simpa only [omega,F_map] using hh
    exact iff_of_false (Nat.not_odd_iff_even.mpr heven) hc

theorem geometric_squarefree (k a b : ℕ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hne : ¬(Even a ∧ Even b)) : Squarefree (F (ZMod 2) (2*k) a b) := by
  classical
  have hd := residue_classification k a b hk ha hb hne
  have hmod : Swan.integralDisc (F ℤ (2*k) a b)%8=1 ∨
      Swan.integralDisc (F ℤ (2*k) a b)%8=5 := by
    by_cases hc : oddCondition k a b
    · rw [if_pos hc] at hd
      right
      have hh := (ZMod.intCast_eq_intCast_iff' (Swan.integralDisc (F ℤ (2*k) a b)) 5 8).mp hd
      simpa using hh
    · rw [if_neg hc] at hd
      left
      have hh := (ZMod.intCast_eq_intCast_iff' (Swan.integralDisc (F ℤ (2*k) a b)) 1 8).mp hd
      simpa using hh
  have hh := Swan.squarefree_of_discriminant_residue (F ℤ (2*k) a b)
    (F_monic ℤ (2*k) a b (by omega)) hmod
  simpa only [F_map] using hh

def oddCountCondition (r a b : ℕ) : Prop := a+b=2 ∨ (Odd (a+b) ∧
  ((r%8=3 ∧ ¬(a=2 ∨ b=2)) ∨ r%8=5 ∨ (r%8=7 ∧ (a=2 ∨ b=2))))

/-- Complete factor-count parity for every odd geometric sum, with squarefreeness. -/
theorem full_geometric_parity (r a b : ℕ) (hr : Odd r) (hr3 : 3 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hne : ¬(Even a ∧ Even b)) :
    Squarefree (∑ i ∈ Finset.range r, (U (ZMod 2) a b)^i) ∧
      (Odd (omega (∑ i ∈ Finset.range r, (U (ZMod 2) a b)^i)) ↔
        oddCountCondition r a b) := by
  have hrodd := Nat.odd_iff.mp hr
  have hk : 0 < r/2 := by omega
  have heq : 2*(r/2)+1=r := by omega
  have hf : F (ZMod 2) (2*(r/2)) a b = ∑ i ∈ Finset.range r, (U (ZMod 2) a b)^i := by
    simp [F,G,Polynomial.sum_comp,heq]
  rw [← hf]
  refine ⟨geometric_squarefree (r/2) a b hk ha hb hne, ?_⟩
  rw [full_parity (r/2) a b hk ha hb hne]
  have hmod : r%8=2*((r/2)%4)+1 := by omega
  have h1 : r/2%4=1 ↔ r%8=3 := by omega
  have h2 : r/2%4=2 ↔ r%8=5 := by omega
  have h3 : r/2%4=3 ↔ r%8=7 := by omega
  simp only [oddCondition,oddCountCondition,h1,h2,h3]

end MersenneGeometricParity


namespace MersenneGeometricParity
open Polynomial Finset A335379

theorem U_translate (a b : ℕ) :
    (U (ZMod 2) a b).comp (X+1) = U (ZMod 2) b a := by
  have htwo : (1 : (ZMod 2)[X])+1=0 := by
    exact CharTwo.add_self_eq_zero _
  simp only [U,T,add_comp,mul_comp,pow_comp,X_comp,one_comp]
  rw [add_assoc,htwo,add_zero,mul_comm]

theorem U_irreducible_swap (a b : ℕ) :
    Irreducible (U (ZMod 2) a b) ↔ Irreducible (U (ZMod 2) b a) := by
  have h := MulEquiv.irreducible_iff (taylorEquiv (1 : ZMod 2))
    (x := U (ZMod 2) a b)
  change Irreducible ((U (ZMod 2) a b).comp (X+C 1)) ↔
    Irreducible (U (ZMod 2) a b) at h
  simpa only [map_one,U_translate] using h.symm

theorem U_one_one_irreducible : Irreducible (U (ZMod 2) 1 1) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [U_degree]
  · intro z
    have hz : z=0 ∨ z=1 := by
      have hh : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
      exact hh z
    rcases hz with rfl | rfl
    · norm_num [IsRoot,U,T]
    · norm_num [IsRoot,U,T]
      decide

theorem qualifying_iff (r n k : ℕ) (hr : r%8=7)
    (hk : k ∈ Finset.Icc 1 (n-1)) :
    (Irreducible (U (ZMod 2) k (n-k)) ∧
      Odd (omega (∑ i ∈ Finset.range r, (U (ZMod 2) k (n-k))^i))) ↔
    (Irreducible (U (ZMod 2) k (n-k)) ∧
      (n=2 ∨ (Odd n ∧ (k=2 ∨ k=n-2)))) := by
  obtain ⟨hk1,hkn⟩ := Finset.mem_Icc.mp hk
  have ha : 0 < k := by omega
  have hb : 0 < n-k := by omega
  have hsum : k+(n-k)=n := by omega
  have heq : n-k=2 ↔ k=n-2 := by omega
  by_cases hi : Irreducible (U (ZMod 2) k (n-k))
  · have hp := (full_geometric_parity r k (n-k)
      (Nat.odd_iff.mpr (by omega)) (by omega) ha hb
      (irreducible_not_both_even _ _ hi)).2
    simpa only [hi,true_and,oddCountCondition,hsum,hr,heq,
      show ¬(7=3) by decide,show ¬(7=5) by decide,
      false_and,false_or,true_and] using hp
  · simp only [hi,false_and]

open Classical in
theorem exact_count (r n : ℕ) (hr : r%8=7) (hn : 2 ≤ n) :
    count r n = if n=2 then 1 else
      if Odd n ∧ Irreducible (U (ZMod 2) 2 (n-2)) then 2 else 0 := by
  classical
  have hfilter :
      (Finset.Icc 1 (n-1)).filter (fun k ↦ Irreducible (U (ZMod 2) k (n-k)) ∧
        Odd (omega (∑ i ∈ Finset.range r, (U (ZMod 2) k (n-k))^i))) =
      (Finset.Icc 1 (n-1)).filter (fun k ↦ Irreducible (U (ZMod 2) k (n-k)) ∧
        (n=2 ∨ (Odd n ∧ (k=2 ∨ k=n-2)))) := by
    apply Finset.filter_congr
    intro k hk
    exact qualifying_iff r n k hr hk
  unfold count
  rw [hfilter]
  by_cases hn2 : n=2
  · subst n
    simp only [show Finset.Icc 1 (2-1)={1} by decide,filter_singleton,
      Nat.reduceSub, true_or, and_true,U_one_one_irreducible,
      if_true,card_singleton]
  · rw [if_neg hn2]
    by_cases hc : Odd n ∧ Irreducible (U (ZMod 2) 2 (n-2))
    · rw [if_pos hc]
      have hneq : 2 ≠ n-2 := by
        have ho := Nat.odd_iff.mp hc.1
        omega
      have hset : (Finset.Icc 1 (n-1)).filter
          (fun k ↦ Irreducible (U (ZMod 2) k (n-k)) ∧
            (n=2 ∨ (Odd n ∧ (k=2 ∨ k=n-2)))) = {2,n-2} := by
        ext k
        simp only [mem_filter,mem_Icc,hn2,false_or,mem_insert,mem_singleton]
        constructor
        · exact fun h ↦ h.2.2.2
        · intro hk
          refine ⟨⟨by omega,by omega⟩,?_,hc.1,hk⟩
          rcases hk with rfl | rfl
          · exact hc.2
          · rw [show n-(n-2)=2 by omega]
            exact (U_irreducible_swap 2 (n-2)).mp hc.2
      rw [hset]
      simp [hneq]
    · rw [if_neg hc]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hki,hi,ho⟩ := Finset.mem_filter.mp hk
      rcases ho with h | ⟨ho,hk⟩
      · exact hn2 h
      · apply hc
        refine ⟨ho,?_⟩
        rcases hk with rfl | rfl
        · exact hi
        · rw [show n-(n-2)=2 by omega] at hi
          exact (U_irreducible_swap (n-2) 2).mp hi

theorem reverse_degree_of_const {K : Type*} [Field K] (P : K[X])
    (hP : P.coeff 0 ≠ 0) : P.reverse.natDegree=P.natDegree := by
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr hP),Nat.sub_zero]

theorem reverse_reverse_of_const {K : Type*} [Field K] (P : K[X])
    (hP : P.coeff 0 ≠ 0) : P.reverse.reverse=P := by
  change (P.reflect P.natDegree).reflect P.reverse.natDegree=P
  rw [reverse_degree_of_const P hP,reflect_reflect]

theorem reverse_isUnit_iff {K : Type*} [Field K] (P : K[X])
    (hP : P.coeff 0 ≠ 0) : IsUnit P.reverse ↔ IsUnit P := by
  have hp : P ≠ 0 := by intro h; simp [h] at hP
  have hr : P.reverse ≠ 0 := reverse_eq_zero.not.mpr hp
  rw [isUnit_iff_degree_eq_zero,isUnit_iff_degree_eq_zero,
    degree_eq_natDegree hr,degree_eq_natDegree hp,reverse_degree_of_const P hP]

theorem reverse_irreducible_of {K : Type*} [Field K] (P : K[X])
    (hP : P.coeff 0 ≠ 0) (hi : Irreducible P) : Irreducible P.reverse := by
  refine ⟨fun hu ↦ hi.not_isUnit ((reverse_isUnit_iff P hP).mp hu),?_⟩
  intro Q R hQR
  have hconst : Q.coeff 0 * R.coeff 0 ≠ 0 := by
    rw [← mul_coeff_zero,← hQR,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hi.ne_zero
  have hfac : P=Q.reverse*R.reverse := by
    rw [← reverse_mul_of_domain,← hQR,reverse_reverse_of_const P hP]
  rcases hi.isUnit_or_isUnit hfac with hQ | hR
  · exact Or.inl ((reverse_isUnit_iff Q (mul_ne_zero_iff.mp hconst).1).mp hQ)
  · exact Or.inr ((reverse_isUnit_iff R (mul_ne_zero_iff.mp hconst).2).mp hR)

theorem reverse_irreducible_iff {K : Type*} [Field K] (P : K[X])
    (hP : P.coeff 0 ≠ 0) : Irreducible P.reverse ↔ Irreducible P := by
  refine ⟨fun hi ↦ ?_,reverse_irreducible_of P hP⟩
  have hh : P.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]
    apply leadingCoeff_ne_zero.mpr
    intro hp
    simp [hp] at hP
  simpa only [reverse_reverse_of_const P hP] using reverse_irreducible_of P.reverse hh hi

theorem reverse_U_two (n : ℕ) (hn : 2 ≤ n) :
    (U (ZMod 2) (n-2) 2).reverse = X^n+X^2+1 := by
  have hsum : n-2+2=n := by omega
  have hp : U (ZMod 2) (n-2) 2 = X^n+X^(n-2)+1 := by
    simp only [U,T,CharTwo.add_sq,one_pow,mul_add,mul_one,← pow_add,hsum]
  change (U (ZMod 2) (n-2) 2).reflect (U (ZMod 2) (n-2) 2).natDegree=_
  rw [U_degree,hsum,hp]
  have hpow (j : ℕ) : (X^j : (ZMod 2)[X]).reflect n = X^(revAt n j) := by
    simpa only [map_one,one_mul] using (reflect_C_mul_X_pow n j (c := (1 : ZMod 2)))
  simp only [reflect_add,hpow,revAt_le (le_refl n),Nat.sub_self,pow_zero,
    revAt_le (Nat.sub_le n 2),show n-(n-2)=2 by omega]
  have hone : (1 : (ZMod 2)[X]).reflect n = X^n := by
    simpa only [map_one,one_mul] using reflect_C (1 : ZMod 2) n
  rw [hone]
  ring

theorem U_two_irreducible_iff_trinomial (n : ℕ) (hn : 2 < n) :
    Irreducible (U (ZMod 2) 2 (n-2)) ↔
      Irreducible (X^n+X^2+1 : (ZMod 2)[X]) := by
  rw [U_irreducible_swap 2 (n-2)]
  have hc : (U (ZMod 2) (n-2) 2).coeff 0 ≠ 0 := by
    simp [U,T,coeff_zero_eq_eval_zero,show n-2 ≠ 0 by omega]
  rw [← reverse_irreducible_iff _ hc,reverse_U_two n (by omega)]

open Classical in
theorem exact_count_trinomial (r n : ℕ) (hr : r%8=7) (hn : 2 ≤ n) :
    count r n = if n=2 then 1 else
      if Odd n ∧ Irreducible (X^n+X^2+1 : (ZMod 2)[X]) then 2 else 0 := by
  rw [exact_count r n hr hn]
  by_cases hh : n=2
  · simp only [hh,if_true]
  · rw [if_neg hh,if_neg hh,U_two_irreducible_iff_trinomial n (by omega)]

end MersenneGeometricParity


open OMA.S_oeis_a335379 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335379.main := by
  classical
  intro n hn
  have heq : a n = MersenneGeometricParity.count 7 n := rfl
  rw [heq,MersenneGeometricParity.exact_count_trinomial 7 n (by decide) hn]
  split_ifs <;> omega
