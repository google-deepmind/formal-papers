/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.GenericPencil
public import PaperLib.Combinatorics.PointPlaneIncidence.LineSurface
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Homogeneous Polynomial Spaces and Bivariate Shift Growth

This module develops basic dimension formulas for spaces of homogeneous polynomials
`homSub n K r`, the coordinate-dropping exact sequence (`dropLastHom` and `mulLastHom`),
and the bivariate shift-growth theorem: a nonzero subspace `J ≤ homSub 2 K j` whose shift
`X₀ · J + X₁ · J` has dimension `dim J + 1` admits a nonzero homogeneous common divisor of
degree `(j + 1) - dim J`.
-/

open scoped Finset

namespace Projectivization

/-! ### 1. Homogeneous polynomial spaces and restriction to the last coordinate zero -/

section HomogDropLast

/-- The `K`-vector space of homogeneous polynomials of degree `r` in `n` variables. -/
public abbrev homSub (n : ℕ) (K : Type*) [Field K] (r : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  MvPolynomial.homogeneousSubmodule (Fin n) K r

public lemma finite_homSub (n : ℕ) (K : Type*) [Field K] (r : ℕ) :
    Module.Finite K (homSub n K r) :=
  TauCeti.homogeneousSubmodule_moduleFinite r

/-- Evaluate the last variable `X (Fin.last m)` at `0`. -/
public noncomputable def dropLast {m : ℕ} {K : Type*} [CommRing K] :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin m) K)
    (fun i : Fin m ↦ MvPolynomial.X i) 0)

@[simp]
public lemma dropLast_X_castSucc {m : ℕ} {K : Type*} [CommRing K] (i : Fin m) :
    dropLast (K := K) (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
  simp [dropLast]

@[simp]
public lemma dropLast_X_last {m : ℕ} {K : Type*} [CommRing K] :
    dropLast (K := K) (MvPolynomial.X (Fin.last m)) = 0 := by
  simp [dropLast]

public lemma eval_dropLast {m : ℕ} {K : Type*} [CommRing K] (a : Fin m → K)
    (f : MvPolynomial (Fin (m + 1)) K) :
    MvPolynomial.eval a (dropLast f) =
      MvPolynomial.eval (Fin.snoc (α := fun _ ↦ K) a 0) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dropLast]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [dropLast_X_last]
    · simp [dropLast_X_castSucc]

public lemma dropLast_rename_castSucc {m : ℕ} {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin m) K) :
    dropLast (MvPolynomial.rename Fin.castSucc p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [dropLast]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, dropLast_X_castSucc]

private lemma dropLast_monomial {m : ℕ} {K : Type*} [CommRing K]
    (s : Fin (m + 1) →₀ ℕ) (c : K) :
    dropLast (MvPolynomial.monomial s c) =
      if s (Fin.last m) = 0 then
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ s i.castSucc) c
      else 0 := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, dropLast, MvPolynomial.aeval_C, ← dropLast,
    Finsupp.prod_fintype _ _ (by simp), map_prod, Fin.prod_univ_castSucc]
  simp only [map_pow, dropLast_X_castSucc, dropLast_X_last]
  split_ifs with hlast
  · rw [hlast, pow_zero, mul_one, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (by simp)]
    rfl
  · rw [zero_pow hlast, mul_zero, mul_zero]

public lemma isHomogeneous_dropLast {m d : ℕ} {K : Type*} [CommRing K]
    {f : MvPolynomial (Fin (m + 1)) K} (hf : f.IsHomogeneous d) :
    (dropLast f).IsHomogeneous d := by
  classical
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [dropLast_monomial]
  split_ifs with hlast
  · refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hdeg : s.degree = d := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.mp hs
        (hf.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne))
    rw [Finsupp.degree_eq_sum] at hdeg ⊢
    rw [Fin.sum_univ_castSucc, hlast, add_zero] at hdeg
    simpa [Finsupp.equivFunOnFinite] using hdeg
  · exact MvPolynomial.isHomogeneous_zero _ _ _

public lemma dropLast_eq_zero_iff_X_dvd {m : ℕ} {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin (m + 1)) K) :
    dropLast f = 0 ↔ MvPolynomial.X (Fin.last m) ∣ f := by
  classical
  constructor
  · intro h0
    have hsupp : ∀ s ∈ f.support, s (Fin.last m) ≠ 0 := by
      intro s hs hlast
      let t : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ s i.castSucc
      have hcoeff : (dropLast f).coeff t = f.coeff s := by
        conv_lhs => rw [f.as_sum]
        rw [map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single s]
        · rw [dropLast_monomial]
          simp [hlast, t]
        · intro s' hs' hne
          rw [dropLast_monomial]
          split_ifs with hlast'
          · rw [MvPolynomial.coeff_monomial]
            refine ite_eq_right_iff.mpr fun hteq ↦ ?_
            exfalso
            apply hne
            ext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · rw [hlast', hlast]
            · have := DFunLike.congr_fun hteq j
              simpa [t, Finsupp.equivFunOnFinite] using this.symm
          · simp
        · intro hnot; exact absurd hs hnot
      rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
      exact MvPolynomial.mem_support_iff.mp hs hcoeff.symm
    let q : MvPolynomial (Fin (m + 1)) K :=
      ∑ s ∈ f.support, MvPolynomial.monomial
        (s - Finsupp.single (Fin.last m) 1) (f.coeff s)
    refine ⟨q, ?_⟩
    conv_lhs => rw [f.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (f.coeff s)) ?_
    ext i
    have hpos : 1 ≤ s (Fin.last m) := Nat.one_le_iff_ne_zero.mpr (hsupp s hs)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [Fin.castSucc_ne_last]
  · rintro ⟨q, rfl⟩
    rw [map_mul, dropLast_X_last, zero_mul]

public lemma dropLast_three_eq_planeRestrict {K : Type*} [Field K]
    (f : MvPolynomial (Fin 4) K) : dropLast f = planeRestrict f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dropLast]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    fin_cases i
    · exact (dropLast_X_castSucc (0 : Fin 3)).trans planeRestrict_X_zero.symm
    · exact (dropLast_X_castSucc (1 : Fin 3)).trans planeRestrict_X_one.symm
    · exact (dropLast_X_castSucc (2 : Fin 3)).trans planeRestrict_X_two.symm
    · exact (dropLast_X_last (m := 3)).trans planeRestrict_X_three.symm

/-- Linear restriction `dropLast` on homogeneous polynomials of degree `r`. -/
public noncomputable def dropLastHom (m : ℕ) (K : Type*) [Field K] (r : ℕ) :
    homSub (m + 1) K r →ₗ[K] homSub m K r where
  toFun p := ⟨dropLast p.val, isHomogeneous_dropLast p.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c p := Subtype.ext (by simp)

public lemma dropLastHom_apply (m : ℕ) (K : Type*) [Field K] (r : ℕ) (p : homSub (m + 1) K r) :
    (dropLastHom m K r p).val = dropLast p.val := by rfl

private lemma dropLastHom_surjective (m : ℕ) (K : Type*) [Field K] (r : ℕ) :
    Function.Surjective (dropLastHom m K r) := by
  intro q
  refine ⟨⟨MvPolynomial.rename Fin.castSucc q.val, ?_⟩,
    Subtype.ext (dropLast_rename_castSucc q.val)⟩
  have hq : q.val.IsHomogeneous r := q.property
  rw [MvPolynomial.mem_homogeneousSubmodule, q.val.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  have hdeg : s.degree = r := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hs
      (hq.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne))
  change (s.mapDomain Fin.castSucc).sum (fun _ n ↦ n) = r
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  exact hdeg

/-- Multiplication by the last variable `X (Fin.last m)` from degree `r` to degree `r + 1`. -/
public noncomputable def mulLastHom (m : ℕ) (K : Type*) [Field K] (r : ℕ) :
    homSub (m + 1) K r →ₗ[K] homSub (m + 1) K (r + 1) where
  toFun p := ⟨MvPolynomial.X (Fin.last m) * p.val, by
    simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (Fin.last m)).mul p.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' c p := Subtype.ext (by simp [Algebra.smul_def, mul_left_comm])

public lemma mulLastHom_apply (m : ℕ) (K : Type*) [Field K] (r : ℕ) (p : homSub (m + 1) K r) :
    (mulLastHom m K r p).val = MvPolynomial.X (Fin.last m) * p.val := by rfl

public lemma mulLastHom_injective (m : ℕ) (K : Type*) [Field K] (r : ℕ) :
    Function.Injective (mulLastHom m K r) := by
  intro p q h
  have h1 : MvPolynomial.X (Fin.last m) * p.val = MvPolynomial.X (Fin.last m) * q.val :=
    congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel₀ (MvPolynomial.X_ne_zero _) h1)

public lemma range_mulLastHom_eq_ker_dropLastHom (m : ℕ) (K : Type*) [Field K] (r : ℕ) :
    LinearMap.range (mulLastHom m K r) = LinearMap.ker (dropLastHom m K (r + 1)) := by
  ext ⟨f, hf⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨g, _⟩, rfl⟩
    change dropLast (MvPolynomial.X (Fin.last m) * g) = 0
    rw [map_mul, dropLast_X_last, zero_mul]
  · intro h0
    change dropLast f = 0 at h0
    obtain ⟨g, hg⟩ := (dropLast_eq_zero_iff_X_dvd f).mp h0
    by_cases hg0 : g = 0
    · exact ⟨0, by simp [mulLastHom, hg, hg0]⟩
    · have hf_ne : f ≠ 0 := by
        rw [hg]; exact mul_ne_zero (MvPolynomial.X_ne_zero _) hg0
      have hg_hom_td : g.IsHomogeneous g.totalDegree :=
        (hg ▸ hf).of_mul_right (MvPolynomial.X_ne_zero (Fin.last m))
      have hdeg :=
        MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero (Fin.last m)) hg0
      rw [← hg, hf.totalDegree hf_ne, MvPolynomial.totalDegree_X] at hdeg
      have hg_deg : g.totalDegree = r := by omega
      exact ⟨⟨g, hg_deg ▸ hg_hom_td⟩, hg.symm⟩

public lemma finrank_homSub_succ (m : ℕ) (K : Type*) [Field K] (r : ℕ) :
    Module.finrank K (homSub (m + 1) K (r + 1)) =
      Module.finrank K (homSub (m + 1) K r) + Module.finrank K (homSub m K (r + 1)) := by
  have hfin1 : Module.Finite K (homSub (m + 1) K (r + 1)) := finite_homSub (m + 1) K (r + 1)
  have hfin2 : Module.Finite K (homSub (m + 1) K r) := finite_homSub (m + 1) K r
  have hfin3 : Module.Finite K (homSub m K (r + 1)) := finite_homSub m K (r + 1)
  have hrn := LinearMap.finrank_range_add_finrank_ker (dropLastHom m K (r + 1))
  have hrange : Module.finrank K (LinearMap.range (dropLastHom m K (r + 1))) =
      Module.finrank K (homSub m K (r + 1)) := by
    rw [LinearMap.range_eq_top.mpr (dropLastHom_surjective m K (r + 1)), finrank_top]
  have hker : Module.finrank K (LinearMap.ker (dropLastHom m K (r + 1))) =
      Module.finrank K (homSub (m + 1) K r) := by
    rw [← range_mulLastHom_eq_ker_dropLastHom]
    exact LinearMap.finrank_range_of_inj (mulLastHom_injective m K r)
  omega

public lemma finrank_map_of_inj {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f)
    (M : Submodule K V) : Module.finrank K (M.map f) = Module.finrank K M := by
  have heq : LinearMap.range (f.comp M.subtype) = M.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← heq]
  exact LinearMap.finrank_range_of_inj (f := f.comp M.subtype)
    (fun a b hab ↦ Subtype.ext (hf hab))

public lemma finrank_homSub_two (K : Type*) [Field K] (r : ℕ) :
    Module.finrank K (homSub 2 K r) = r + 1 :=
  TauCeti.finrank_homogeneousSubmodule_fin_two K r

public lemma finrank_homSub_three_sub_ge (K : Type*) [Field K] {j a : ℕ} (ha : a ≤ j) :
    a * (j + 1 - a) ≤
      Module.finrank K (homSub 3 K j) - Module.finrank K (homSub 3 K (j - a)) := by
  have hmono : ∀ n k : ℕ, Module.finrank K (homSub 3 K n) ≤
      Module.finrank K (homSub 3 K (n + k)) := by
    intro n k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h1 := finrank_homSub_succ 2 K (n + k)
      change Module.finrank K (homSub 3 K (n + k + 1)) =
        Module.finrank K (homSub 3 K (n + k)) + Module.finrank K (homSub 2 K (n + k + 1)) at h1
      rw [← Nat.add_assoc]
      omega
  induction a with
  | zero => simp
  | succ a ih =>
    have ha' : a ≤ j := by omega
    have hstep := finrank_homSub_succ 2 K (j - (a + 1))
    change Module.finrank K (homSub 3 K (j - (a + 1) + 1)) =
      Module.finrank K (homSub 3 K (j - (a + 1))) +
        Module.finrank K (homSub 2 K (j - (a + 1) + 1)) at hstep
    have hsub : j - (a + 1) + 1 = j - a := by omega
    rw [hsub, finrank_homSub_two] at hstep
    have hle1 : Module.finrank K (homSub 3 K (j - a)) ≤ Module.finrank K (homSub 3 K j) := by
      have := hmono (j - a) a
      rwa [Nat.sub_add_cancel ha'] at this
    have hle2 : Module.finrank K (homSub 3 K (j - (a + 1))) ≤
        Module.finrank K (homSub 3 K (j - a)) := by omega
    have hih := ih ha'
    have hmul : (a + 1) * (j + 1 - (a + 1)) ≤ a * (j + 1 - a) + (j - a + 1) := by
      have h1 : j + 1 - (a + 1) = j - a := by omega
      have h2 : j + 1 - a = j - a + 1 := by omega
      rw [h1, h2]
      nlinarith
    omega

end HomogDropLast

/-! ### 2. Bivariate homogeneous subspaces: growth and common divisors -/

section BivariateSubspace

/-- Multiplication by variable `X i` (`i : Fin 2`) on homogeneous bivariate polynomials. -/
public noncomputable def mulVar2 (i : Fin 2) (K : Type*) [Field K] (d : ℕ) :
    homSub 2 K d →ₗ[K] homSub 2 K (d + 1) where
  toFun p := ⟨MvPolynomial.X i * p.val, by
    simpa [add_comm] using (MvPolynomial.isHomogeneous_X K i).mul p.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' c p := Subtype.ext (by simp [Algebra.smul_def, mul_left_comm])

public lemma mulVar2_apply (i : Fin 2) (K : Type*) [Field K] (d : ℕ) (p : homSub 2 K d) :
    (mulVar2 i K d p).val = MvPolynomial.X i * p.val := by rfl

private lemma mulVar2_injective (i : Fin 2) (K : Type*) [Field K] (d : ℕ) :
    Function.Injective (mulVar2 i K d) := by
  intro p q h
  exact Subtype.ext (mul_left_cancel₀ (MvPolynomial.X_ne_zero i) (congrArg Subtype.val h))

/-- `X₀ · M + X₁ · M ⊆ homSub 2 K (d + 1)`. -/
public noncomputable def shiftSum {K : Type*} [Field K] {d : ℕ}
    (M : Submodule K (homSub 2 K d)) : Submodule K (homSub 2 K (d + 1)) :=
  M.map (mulVar2 0 K d) ⊔ M.map (mulVar2 1 K d)

public lemma shiftSum_eq {K : Type*} [Field K] {d : ℕ} (M : Submodule K (homSub 2 K d)) :
    shiftSum M = M.map (mulVar2 0 K d) ⊔ M.map (mulVar2 1 K d) := by rfl

public lemma finrank_shiftSum_ge {K : Type*} [Field K] {d : ℕ}
    {M : Submodule K (homSub 2 K d)} (hM : M ≠ ⊥) :
    Module.finrank K M + 1 ≤ Module.finrank K (shiftSum M) := by
  classical
  have hfin_d : Module.Finite K (homSub 2 K d) := finite_homSub 2 K d
  have hfin_s : Module.Finite K (homSub 2 K (d + 1)) := finite_homSub 2 K (d + 1)
  have hM0_dim : Module.finrank K (M.map (mulVar2 0 K d)) = Module.finrank K M :=
    finrank_map_of_inj (mulVar2_injective 0 K d) M
  have hne : M.map (mulVar2 0 K d) ≠ shiftSum M := by
    intro heq
    have hex : ∃ k : ℕ, ∃ f ∈ M, ∃ s ∈ f.val.support, s 1 = k := by
      obtain ⟨f, hfM, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
      have hne0 : f.val ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
      obtain ⟨s, hs⟩ := Finset.ne_empty_iff_nonempty.mp
        (MvPolynomial.support_eq_empty.not.mpr hne0)
      exact ⟨s 1, f, hfM, s, hs, rfl⟩
    let k := Nat.find hex
    obtain ⟨f, hfM, s, hs, hsk⟩ := Nat.find_spec hex
    have hmem : mulVar2 0 K d f ∈ M.map (mulVar2 1 K d) := by
      have h1 : M.map (mulVar2 1 K d) ≤ M.map (mulVar2 0 K d) := heq ▸ le_sup_right
      have h2 : Module.finrank K (M.map (mulVar2 1 K d)) =
          Module.finrank K (M.map (mulVar2 0 K d)) := by
        rw [hM0_dim, finrank_map_of_inj (mulVar2_injective 1 K d) M]
      have hEq01 : M.map (mulVar2 1 K d) = M.map (mulVar2 0 K d) :=
        Submodule.eq_of_le_of_finrank_eq h1 h2
      rw [hEq01]
      exact Submodule.mem_map_of_mem hfM
    obtain ⟨g, hgM, hfg⟩ := hmem
    have hfg1 : MvPolynomial.X 1 * g.val = MvPolynomial.X 0 * f.val := congrArg Subtype.val hfg
    have hcoeff_ne : (MvPolynomial.X 0 * f.val).coeff (s + Finsupp.single 0 1) ≠ 0 := by
      rw [MvPolynomial.X, add_comm s, MvPolynomial.coeff_monomial_mul', one_mul]
      simpa using MvPolynomial.mem_support_iff.mp hs
    rw [← hfg1] at hcoeff_ne
    have hmem_supp : s + Finsupp.single 0 1 ∈ (MvPolynomial.X 1 * g.val).support :=
      MvPolynomial.mem_support_iff.mpr hcoeff_ne
    have hsupp_sub := MvPolynomial.support_mul (MvPolynomial.X (1 : Fin 2)) g.val hmem_supp
    rw [Finset.mem_add] at hsupp_sub
    obtain ⟨u, hu, t, ht, hut⟩ := hsupp_sub
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hu
    subst hu
    have h1 := DFunLike.congr_fun hut 1
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero] at h1
    have hlt : t 1 < k := by omega
    exact Nat.find_min hex hlt ⟨g, hgM, t, ht, rfl⟩
  have hlt : M.map (mulVar2 0 K d) < shiftSum M := lt_of_le_of_ne le_sup_left hne
  have hfl := Submodule.finrank_lt_finrank_of_lt hlt
  omega

private lemma X_zero_not_associated_X_one (K : Type*) [Field K] :
    ¬ Associated (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) (MvPolynomial.X 1) := by
  rintro ⟨u, hu⟩
  have h0 := congrArg (MvPolynomial.eval ![0, 1]) hu
  simp at h0

private lemma eq_top_of_finrank_shiftSum_eq {K : Type*} [Field K] :
    ∀ {d : ℕ} {M : Submodule K (homSub 2 K d)}, M ≠ ⊥ →
      Module.finrank K (shiftSum M) = Module.finrank K M + 1 →
      (∀ q : MvPolynomial (Fin 2) K, (∀ f ∈ M, q ∣ f.val) → IsUnit q) →
      M = ⊤ := by
  intro d
  induction d with
  | zero =>
    intro M hM _ _
    have hfin0 : Module.Finite K (homSub 2 K 0) := finite_homSub 2 K 0
    have hfin : Module.finrank K (homSub 2 K 0) = 1 := finrank_homSub_two K 0
    have hpos : 0 < Module.finrank K M :=
      Module.finrank_pos_iff_exists_ne_zero.mpr (by
        obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
        exact ⟨⟨f, hf⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩)
    have hle : Module.finrank K M ≤ 1 := hfin ▸ Submodule.finrank_le M
    exact Submodule.eq_top_of_finrank_eq (by omega)
  | succ d ih =>
    intro M hM hdim hgcd
    have hfin_d : Module.Finite K (homSub 2 K d) := finite_homSub 2 K d
    have hfin_s : Module.Finite K (homSub 2 K (d + 1)) := finite_homSub 2 K (d + 1)
    have hfin_s2 : Module.Finite K (homSub 2 K (d + 2)) := finite_homSub 2 K (d + 2)
    have hinf_dim :
        Module.finrank K ↥(M.map (mulVar2 0 K (d + 1)) ⊓ M.map (mulVar2 1 K (d + 1))) =
          Module.finrank K M - 1 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (M.map (mulVar2 0 K (d + 1))) (M.map (mulVar2 1 K (d + 1)))
      rw [finrank_map_of_inj (mulVar2_injective 0 K (d + 1)) M,
        finrank_map_of_inj (mulVar2_injective 1 K (d + 1)) M] at hsup
      change Module.finrank K (shiftSum M) + _ = _ at hsup
      omega
    let N : Submodule K (homSub 2 K d) :=
      M.comap (mulVar2 0 K d) ⊓ M.comap (mulVar2 1 K d)
    have hN_dim : Module.finrank K N = Module.finrank K M - 1 := by
      let φ : N →ₗ[K] ↥(M.map (mulVar2 0 K (d + 1)) ⊓ M.map (mulVar2 1 K (d + 1))) :=
        { toFun := fun h ↦
            ⟨mulVar2 0 K (d + 1) (mulVar2 1 K d h.val),
              ⟨⟨mulVar2 1 K d h.val, h.property.2, rfl⟩,
                ⟨mulVar2 0 K d h.val, h.property.1, Subtype.ext (by
                  change MvPolynomial.X 1 * (MvPolynomial.X 0 * h.val.val) =
                    MvPolynomial.X 0 * (MvPolynomial.X 1 * h.val.val)
                  ring)⟩⟩⟩
          map_add' := fun a b ↦ Subtype.ext (Subtype.ext (by
            change MvPolynomial.X 0 * (MvPolynomial.X 1 * (a.val.val + b.val.val)) =
              MvPolynomial.X 0 * (MvPolynomial.X 1 * a.val.val) +
                MvPolynomial.X 0 * (MvPolynomial.X 1 * b.val.val)
            ring))
          map_smul' := fun c a ↦ Subtype.ext (Subtype.ext (by
            change MvPolynomial.X 0 * (MvPolynomial.X 1 * (c • a.val.val)) =
              c • (MvPolynomial.X 0 * (MvPolynomial.X 1 * a.val.val))
            simp [Algebra.smul_def]; ring)) }
      have hφ_inj : Function.Injective φ := fun a b hab ↦ by
        have hval := congrArg (fun x ↦ x.val.val) hab
        change MvPolynomial.X 0 * (MvPolynomial.X 1 * a.val.val) =
          MvPolynomial.X 0 * (MvPolynomial.X 1 * b.val.val) at hval
        exact Subtype.ext (Subtype.ext
          (mul_left_cancel₀ (MvPolynomial.X_ne_zero 1)
            (mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) hval)))
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨w, ⟨f, hfM, hwf⟩, ⟨g, hgM, hwg⟩⟩
        have heq : MvPolynomial.X 0 * f.val = MvPolynomial.X 1 * g.val := by
          have h1 := congrArg Subtype.val hwf
          have h2 := congrArg Subtype.val hwg
          exact h1.trans h2.symm
        have hX1_prime : Prime (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) :=
          MvPolynomial.prime_X
        have hX1_dvd_f : MvPolynomial.X 1 ∣ f.val := by
          rcases hX1_prime.dvd_or_dvd ⟨g.val, heq⟩ with h1 | h2
          · exfalso
            obtain ⟨r, hr⟩ := h1
            have hX0_irr : Irreducible (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) :=
              (MvPolynomial.prime_X (i := (0 : Fin 2))).irreducible
            rcases hX0_irr.isUnit_or_isUnit hr with hu | hru
            · exact hX1_prime.not_isUnit hu
            · exact X_zero_not_associated_X_one K ⟨hru.unit⁻¹, by
                rw [hr, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
          · exact h2
        obtain ⟨h, hh⟩ := hX1_dvd_f
        have hh_hom : h.IsHomogeneous d := by
          by_cases hh0 : h = 0
          · rw [hh0]; exact MvPolynomial.isHomogeneous_zero _ _ _
          · have hf_ne : f.val ≠ 0 := by rw [hh]; exact mul_ne_zero (MvPolynomial.X_ne_zero 1) hh0
            have h1 := (hh ▸ f.property).of_mul_right (MvPolynomial.X_ne_zero (1 : Fin 2))
            have hdeg := MvPolynomial.totalDegree_mul_of_isDomain
              (MvPolynomial.X_ne_zero (1 : Fin 2)) hh0
            rw [← hh, f.property.totalDegree hf_ne, MvPolynomial.totalDegree_X] at hdeg
            have hd : h.totalDegree = d := by omega
            exact hd ▸ h1
        have hX0h : MvPolynomial.X 0 * h = g.val := by
          apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (1 : Fin 2))
          calc MvPolynomial.X 1 * (MvPolynomial.X 0 * h)
              = MvPolynomial.X 0 * (MvPolynomial.X 1 * h) := by ring
            _ = MvPolynomial.X 0 * f.val := by rw [← hh]
            _ = MvPolynomial.X 1 * g.val := heq
        have hhN : (⟨h, hh_hom⟩ : homSub 2 K d) ∈ N := by
          refine ⟨?_, ?_⟩
          · change mulVar2 0 K d ⟨h, hh_hom⟩ ∈ M
            have : mulVar2 0 K d ⟨h, hh_hom⟩ = g := Subtype.ext hX0h
            rw [this]; exact hgM
          · change mulVar2 1 K d ⟨h, hh_hom⟩ ∈ M
            have : mulVar2 1 K d ⟨h, hh_hom⟩ = f := Subtype.ext hh.symm
            rw [this]; exact hfM
        refine ⟨⟨⟨h, hh_hom⟩, hhN⟩, Subtype.ext (Subtype.ext ?_)⟩
        change MvPolynomial.X 0 * (MvPolynomial.X 1 * h) = w.val
        rw [← hh]
        exact congrArg Subtype.val hwf
      rw [← hinf_dim]
      exact (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).finrank_eq
    by_cases hN0 : N = ⊥
    · exfalso
      have hNdim0 : Module.finrank K N = 0 := by rw [hN0, finrank_bot]
      have hMpos : 0 < Module.finrank K M :=
        Module.finrank_pos_iff_exists_ne_zero.mpr (by
          obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
          exact ⟨⟨f, hf⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩)
      have hM1 : Module.finrank K M = 1 := by omega
      obtain ⟨f, hfM, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
      have hspan : Submodule.span K ({⟨f, hfM⟩} : Set M) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [hM1, finrank_span_singleton (fun h0 ↦ hf0 (congrArg Subtype.val h0))])
      have hf_dvd : ∀ g ∈ M, f.val ∣ g.val := by
        intro g hgM
        have hmem : (⟨g, hgM⟩ : M) ∈ Submodule.span K ({⟨f, hfM⟩} : Set M) := by
          rw [hspan]; trivial
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        refine ⟨MvPolynomial.C c, ?_⟩
        have hval := congrArg (fun x : M ↦ x.val.val) hc
        simpa [Algebra.smul_def, mul_comm] using hval.symm
      have hf_unit : IsUnit f.val := hgcd f.val hf_dvd
      have hf_ne : f.val ≠ 0 := fun h0 ↦ hf0 (Subtype.ext h0)
      have hdeg0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hf_ne).mp hf_unit
      rw [f.property.totalDegree hf_ne] at hdeg0
      omega
    · have hsub : shiftSum N ≤ M := by
        refine sup_le ?_ ?_
        · rintro _ ⟨h, hhN, rfl⟩; exact hhN.1
        · rintro _ ⟨h, hhN, rfl⟩; exact hhN.2
      have hge := finrank_shiftSum_ge hN0
      have hle := Submodule.finrank_mono hsub
      have hMpos : 1 ≤ Module.finrank K M := by
        have hpos : 0 < Module.finrank K M :=
          Module.finrank_pos_iff_exists_ne_zero.mpr (by
            obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
            exact ⟨⟨f, hf⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩)
        omega
      have hshift_eq : shiftSum N = M :=
        Submodule.eq_of_le_of_finrank_eq hsub (by omega)
      have hN_shift_dim : Module.finrank K (shiftSum N) = Module.finrank K N + 1 := by
        rw [hshift_eq]; omega
      have hN_gcd : ∀ q : MvPolynomial (Fin 2) K, (∀ h ∈ N, q ∣ h.val) → IsUnit q := by
        intro q hq
        refine hgcd q fun f hfM ↦ ?_
        rw [← hshift_eq] at hfM
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hfM
        obtain ⟨h₁, hh₁, rfl⟩ := ha
        obtain ⟨h₂, hh₂, rfl⟩ := hb
        exact dvd_add (dvd_mul_of_dvd_right (hq h₁ hh₁) _)
          (dvd_mul_of_dvd_right (hq h₂ hh₂) _)
      have hN_top : N = ⊤ := ih hN0 hN_shift_dim hN_gcd
      rw [← hshift_eq, hN_top, eq_top_iff]
      rintro ⟨f, hf⟩ _
      have hsum : (⟨f, hf⟩ : homSub 2 K (d + 1)) =
          ∑ s ∈ f.support.attach,
            if h0 : 1 ≤ s.val 0 then
              mulVar2 0 K d ⟨MvPolynomial.monomial (s.val - Finsupp.single 0 1) (f.coeff s.val),
                MvPolynomial.isHomogeneous_monomial _ (by
                  have hdeg : s.val.degree = d + 1 := by
                    by_contra hne
                    exact MvPolynomial.mem_support_iff.mp s.property
                      (hf.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne))
                  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg ⊢
                  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
                    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), tsub_zero]
                  omega)⟩
            else
              mulVar2 1 K d ⟨MvPolynomial.monomial (s.val - Finsupp.single 1 1) (f.coeff s.val),
                MvPolynomial.isHomogeneous_monomial _ (by
                  have hdeg : s.val.degree = d + 1 := by
                    by_contra hne
                    exact MvPolynomial.mem_support_iff.mp s.property
                      (hf.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne))
                  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg ⊢
                  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
                    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), tsub_zero]
                  omega)⟩ := by
        apply Subtype.ext
        change f = _
        conv_lhs => rw [f.as_sum, ← Finset.sum_attach]
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hdeg : s.val.degree = d + 1 := by
          by_contra hne
          exact MvPolynomial.mem_support_iff.mp s.property
            (hf.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne))
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
        split_ifs with h0
        · change MvPolynomial.monomial s.val (f.coeff s.val) =
            MvPolynomial.X 0 * MvPolynomial.monomial (s.val - Finsupp.single 0 1) (f.coeff s.val)
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          refine congrArg (fun d ↦ MvPolynomial.monomial d (f.coeff s.val)) ?_
          ext j; fin_cases j <;> simp; omega
        · change MvPolynomial.monomial s.val (f.coeff s.val) =
            MvPolynomial.X 1 * MvPolynomial.monomial (s.val - Finsupp.single 1 1) (f.coeff s.val)
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          refine congrArg (fun d ↦ MvPolynomial.monomial d (f.coeff s.val)) ?_
          ext j; fin_cases j <;> simp; omega
      rw [hsum]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      split_ifs
      · exact Submodule.mem_sup_left (Submodule.mem_map_of_mem trivial)
      · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem trivial)

/-- If a nonzero subspace `J ≤ homSub 2 K j` has minimal shift growth
`finrank (shiftSum J) = finrank J + 1`, then `J` has a nonzero homogeneous common divisor `G`
of degree `a = (j + 1) - finrank J`. -/
public theorem exists_common_divisor_bivariate {K : Type*} [Field K] {j : ℕ}
    {J : Submodule K (homSub 2 K j)} (hJ : J ≠ ⊥)
    (hdim : Module.finrank K (shiftSum J) = Module.finrank K J + 1) :
    ∃ G : MvPolynomial (Fin 2) K, G ≠ 0 ∧ G.IsHomogeneous ((j + 1) - Module.finrank K J) ∧
      ∀ f ∈ J, G ∣ f.val := by
  classical
  have hfin_j : Module.Finite K (homSub 2 K j) := finite_homSub 2 K j
  have hfin_j1 : Module.Finite K (homSub 2 K (j + 1)) := finite_homSub 2 K (j + 1)
  let P : ℕ → Prop := fun b ↦
    ∃ G : MvPolynomial (Fin 2) K, G ≠ 0 ∧ G.IsHomogeneous b ∧ ∀ f ∈ J, G ∣ f.val
  have hP0 : P 0 := ⟨1, one_ne_zero, MvPolynomial.isHomogeneous_one _ _, fun _ _ ↦ one_dvd _⟩
  have hP_le : ∀ b, P b → b ≤ j := by
    rintro b ⟨G, hG0, hGhom, hGdvd⟩
    obtain ⟨f, hfJ, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    obtain ⟨q, hq⟩ := hGdvd f hfJ
    have hf_ne : f.val ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hf_ne)
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hG0 hq_ne
    rw [← hq, f.property.totalDegree hf_ne, hGhom.totalDegree hG0] at hmul
    omega
  let b := Nat.findGreatest P j
  have hPb : P b := Nat.findGreatest_spec (Nat.zero_le j) hP0
  have hbj : b ≤ j := hP_le b hPb
  obtain ⟨G, hG0, hGhom, hGdvd⟩ := hPb
  let mulG : homSub 2 K (j - b) →ₗ[K] homSub 2 K j :=
    { toFun := fun q ↦ ⟨G * q.val, by
        have h := hGhom.mul q.property
        rwa [Nat.add_sub_cancel' hbj] at h⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (by simp [Algebra.smul_def, mul_left_comm]) }
  have hmulG_inj : Function.Injective mulG := fun a b hab ↦
    Subtype.ext (mul_left_cancel₀ hG0 (congrArg Subtype.val hab))
  let mulG1 : homSub 2 K (j - b + 1) →ₗ[K] homSub 2 K (j + 1) :=
    { toFun := fun q ↦ ⟨G * q.val, by
        have h := hGhom.mul q.property
        have hadd : b + (j - b + 1) = j + 1 := by omega
        rwa [hadd] at h⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (by simp [Algebra.smul_def, mul_left_comm]) }
  have hmulG1_inj : Function.Injective mulG1 := fun a b hab ↦
    Subtype.ext (mul_left_cancel₀ hG0 (congrArg Subtype.val hab))
  let M : Submodule K (homSub 2 K (j - b)) := J.comap mulG
  have hM_map : M.map mulG = J := by
    apply le_antisymm (Submodule.map_comap_le _ _)
    intro f hfJ
    obtain ⟨q, hq⟩ := hGdvd f hfJ
    have hq_hom : q.IsHomogeneous (j - b) := by
      by_cases hq0 : q = 0
      · rw [hq0]; exact MvPolynomial.isHomogeneous_zero _ _ _
      · have hf_ne : f.val ≠ 0 := by rw [hq]; exact mul_ne_zero hG0 hq0
        have h1 := (hq ▸ f.property).of_mul_right hG0
        have hmul := MvPolynomial.totalDegree_mul_of_isDomain hG0 hq0
        rw [← hq, f.property.totalDegree hf_ne, hGhom.totalDegree hG0] at hmul
        have hqd : q.totalDegree = j - b := by omega
        exact hqd ▸ h1
    refine ⟨⟨q, hq_hom⟩, ?_, Subtype.ext hq.symm⟩
    change mulG ⟨q, hq_hom⟩ ∈ J
    have : mulG ⟨q, hq_hom⟩ = f := Subtype.ext hq.symm
    rwa [this]
  have hM_dim : Module.finrank K M = Module.finrank K J := by
    rw [← hM_map, finrank_map_of_inj hmulG_inj M]
  have hM_ne : M ≠ ⊥ := by
    intro h0; rw [h0, Submodule.map_bot] at hM_map; exact hJ hM_map.symm
  have hshift_map : (shiftSum M).map mulG1 = shiftSum J := by
    rw [shiftSum, shiftSum, Submodule.map_sup, ← hM_map]
    congr 1
    · ext x; simp only [Submodule.mem_map]
      constructor
      · rintro ⟨_, ⟨q, hqM, rfl⟩, rfl⟩
        exact ⟨mulG q, ⟨q, hqM, rfl⟩, Subtype.ext (by
          change MvPolynomial.X 0 * (G * q.val) = G * (MvPolynomial.X 0 * q.val); ring)⟩
      · rintro ⟨_, ⟨q, hqM, rfl⟩, rfl⟩
        exact ⟨mulVar2 0 K (j - b) q, ⟨q, hqM, rfl⟩, Subtype.ext (by
          change G * (MvPolynomial.X 0 * q.val) = MvPolynomial.X 0 * (G * q.val); ring)⟩
    · ext x; simp only [Submodule.mem_map]
      constructor
      · rintro ⟨_, ⟨q, hqM, rfl⟩, rfl⟩
        exact ⟨mulG q, ⟨q, hqM, rfl⟩, Subtype.ext (by
          change MvPolynomial.X 1 * (G * q.val) = G * (MvPolynomial.X 1 * q.val); ring)⟩
      · rintro ⟨_, ⟨q, hqM, rfl⟩, rfl⟩
        exact ⟨mulVar2 1 K (j - b) q, ⟨q, hqM, rfl⟩, Subtype.ext (by
          change G * (MvPolynomial.X 1 * q.val) = MvPolynomial.X 1 * (G * q.val); ring)⟩
  have hM_shift_dim : Module.finrank K (shiftSum M) = Module.finrank K M + 1 := by
    rw [hM_dim, ← finrank_map_of_inj hmulG1_inj (shiftSum M), hshift_map, hdim]
  have hM_gcd : ∀ r : MvPolynomial (Fin 2) K, (∀ q ∈ M, r ∣ q.val) → IsUnit r := by
    intro r hr
    by_contra hnu
    obtain ⟨q₀, hq₀M, hq₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
    have hq₀_ne : q₀.val ≠ 0 := fun h ↦ hq₀0 (Subtype.ext h)
    obtain ⟨s, hs⟩ := hr q₀ hq₀M
    have hr_ne : r ≠ 0 := left_ne_zero_of_mul (hs ▸ hq₀_ne)
    have hs_ne : s ≠ 0 := right_ne_zero_of_mul (hs ▸ hq₀_ne)
    have hr_hom : r.IsHomogeneous r.totalDegree := (hs ▸ q₀.property).of_mul_left hs_ne
    have hr_pos : 1 ≤ r.totalDegree := by
      by_contra h0
      exact hnu ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hr_ne).mpr (by omega))
    have hGr_P : P (b + r.totalDegree) := by
      refine ⟨G * r, mul_ne_zero hG0 hr_ne, hGhom.mul hr_hom, fun f hfJ ↦ ?_⟩
      rw [← hM_map] at hfJ
      obtain ⟨q, hqM, rfl⟩ := hfJ
      exact mul_dvd_mul_left G (hr q hqM)
    have hle := Nat.le_findGreatest (hP_le _ hGr_P) hGr_P
    omega
  have hM_top : M = ⊤ := eq_top_of_finrank_shiftSum_eq hM_ne hM_shift_dim hM_gcd
  have hJ_dim : Module.finrank K J = j - b + 1 := by
    rw [← hM_dim, hM_top, finrank_top, finrank_homSub_two]
  have hb_eq : b = (j + 1) - Module.finrank K J := by omega
  exact ⟨G, hG0, hb_eq ▸ hGhom, hGdvd⟩

end BivariateSubspace


end Projectivization
