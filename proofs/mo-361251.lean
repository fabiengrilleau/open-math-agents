import OMAStatements.S_mo_361251
-- Credit: @fabiengrilleau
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
The remaining development gives an elementary all-degree proof of discriminant
invariance modulo 8 (MathOverflow 361251), using lemmas developed for OEIS A335379.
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


end Swan

namespace DiscriminantModEight
open Polynomial MvPolynomial Swan

theorem odd_square_mod_eight (s : ℤ) (hs : Odd s) : s^2 % 8 = 1 := by
  have hp := Int.odd_iff.mp hs
  have hlo := Int.emod_nonneg s (by norm_num : (8 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos s (by norm_num : (0 : ℤ) < 8)
  have hsq : s^2 % 8 = (s % 8)^2 % 8 := by
    simpa only [pow_two] using Int.mul_emod s s 8
  interval_cases h : s % 8 <;> norm_num [h] at hsq <;> omega

theorem square_sub_four_mod_eight (s t u v : ℤ)
    (hodd : Odd (s^2 - 4*u)) (hs : s ≡ t [ZMOD 2]) (hu : u ≡ v [ZMOD 2]) :
    s^2 - 4*u ≡ t^2 - 4*v [ZMOD 8] := by
  have he : Even (4*u) := ⟨2*u, by ring⟩
  have hsqodd : Odd (s^2) := by simpa using hodd.add_even he
  have hsodd : Odd s := (Int.odd_pow' (by decide : (2 : ℕ) ≠ 0)).mp hsqodd
  have htodd : Odd t := Int.odd_iff.mpr (by
    change s % 2 = t % 2 at hs
    rw [← hs]
    exact Int.odd_iff.mp hsodd)
  have hs8 := odd_square_mod_eight s hsodd
  have ht8 := odd_square_mod_eight t htodd
  change u % 2 = v % 2 at hu
  change (s^2 - 4*u) % 8 = (t^2 - 4*v) % 8
  rw [Int.sub_emod (s^2) (4*u), Int.sub_emod (t^2) (4*v), hs8, ht8]
  congr 1
  omega

theorem eval_mod_two {n : ℕ} (c d : Fin n → ℤ)
    (h : ∀ i, (c i : ZMod 2) = (d i : ZMod 2)) (p : MvPolynomial (Fin n) ℤ) :
    aeval c p ≡ aeval d p [ZMOD 2] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  rw [cast_aeval, cast_aeval, funext h]

theorem discPoly_mod_eight {n : ℕ} (c d : Fin n → ℤ)
    (h : ∀ i, (c i : ZMod 2) = (d i : ZMod 2))
    (ho : Odd (aeval c (discPoly n))) :
    aeval c (discPoly n) ≡ aeval d (discPoly n) [ZMOD 8] := by
  simp only [discPoly, map_sub, map_pow, map_mul, map_ofNat] at ho ⊢
  exact square_sub_four_mod_eight _ _ _ _ ho
    (eval_mod_two c d h (sumPoly n)) (eval_mod_two c d h (productPoly n))

theorem integralDisc_eq_discr (f : ℤ[X]) (hf : f.Monic) : integralDisc f = f.discr := by
  by_cases hn : f.natDegree = 0
  · have hfone : f = 1 := eq_one_of_monic_natDegree_zero hf hn
    subst f
    change integralDisc 1 = (Polynomial.C (1 : ℤ)).discr
    rw [discr_C, integralDisc_eq_signed_resultant _ (by simp)]
    simp
  · rw [integralDisc_eq_signed_resultant f hf,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)),
      hf.leadingCoeff, mul_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp

theorem general (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hmod : f.map (Int.castRingHom (ZMod 2)) = g.map (Int.castRingHom (ZMod 2)))
    (hodd : Odd f.discr) : f.discr ≡ g.discr [ZMOD 8] := by
  have hd : f.natDegree = g.natDegree :=
    (hf.natDegree_map _).symm.trans ((congrArg natDegree hmod).trans (hg.natDegree_map _))
  have hc (i : ℕ) : (f.coeff i : ZMod 2) = (g.coeff i : ZMod 2) := by
    simpa only [Polynomial.coeff_map, Int.coe_castRingHom] using
      congrArg (fun p ↦ Polynomial.coeff p i) hmod
  rw [← integralDisc_eq_discr f hf] at hodd ⊢
  rw [← integralDisc_eq_discr g hg]
  unfold integralDisc coeffVector at hodd ⊢
  rw [← hd]
  apply discPoly_mod_eight _ _ _ hodd
  intro i
  push_cast
  rw [hc]

end DiscriminantModEight

/-- Full all-degree answer to MathOverflow 361251. -/
theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg _ hmod hodd
  exact DiscriminantModEight.general f g hf hg hmod hodd
