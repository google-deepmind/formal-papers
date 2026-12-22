/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.TriangleGroup.Coxeter
public import Mathlib.GroupTheory.ResiduallyFinite

import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.GroupTheory.Coxeter.Geometric.Integral
import TauCeti.GroupTheory.TriangleGroup.Cyclic

/-!
# Residual Finiteness of Finitely Generated Coxeter Groups and Triangle Groups

This module proves that every finitely generated Coxeter group is residually finite by realizing
its faithful geometric reflection representation over a finitely generated integral subring `R` of
`ℝ` (generated over `ℤ` by the algebraic integers `-2 * cos (π / M i j)`). Since `R` is a
finitely generated torsion-free `ℤ`-module, `I →₀ R` is a finite-rank free `ℤ`-module, yielding a
faithful integral matrix representation `M.Group →* GL ι ℤ` and hence residual finiteness by
congruence reduction modulo positive integers. It then deduces residual finiteness of all von Dyck
triangle groups `Δ(a, b, c)` across `ℕ³`, together with a quantitative finite-index normal subgroup
separation lemma achieving arbitrarily large index for infinite triangle groups. All results are
proved under standard Lean axioms.

## Main results

* `PaperLib.CoxeterMatrix.residuallyFinite_group`, `PaperLib.CoxeterSystem.residuallyFinite`:
  residual finiteness of every finitely generated Coxeter group and every finite-rank Coxeter
  system.
* `PaperLib.Group.exists_finiteIndexNormalSubgroup_disjoint_and_le_index`: in any infinite
  residually finite group, every finite set avoiding `1` is avoided by a finite-index normal
  subgroup of index at least any prescribed bound `n₀`.
* `PaperLib.TriangleGroup.residuallyFinite`: every triangle group `TauCeti.TriangleGroup a b c`
  (`a, b, c : ℕ`) is residually finite.
* `PaperLib.TriangleGroup.exists_finiteIndexNormalSubgroup_disjoint_and_le_index`: quantitative
  finite-index normal subgroup separation for infinite triangle groups.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Springer (2002).
* M. W. Davis, *The Geometry and Topology of Coxeter Groups*, Princeton Univ. Press (2008).
* A. I. Mal'cev, *On isomorphic matrix representations of infinite groups*, Mat. Sb. 8(50) (1940),
  405–422.
-/

public section

namespace PaperLib

/-! ### Auxiliary Residual-Finiteness Permanence and Integrality Lemmas -/

section Helpers

private theorem residuallyFinite_of_injective {G H : Type*} [Group G] [Group H]
    [_root_.Group.ResiduallyFinite H] {f : G →* H} (hf : Function.Injective f) :
    _root_.Group.ResiduallyFinite G := by
  rw [_root_.Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  exact fun g hg ↦ hf <| (_root_.Group.eq_one_of_forall_finiteIndexNormalSubgroup (f g) fun K ↦
    hg (K.comap f)).trans (map_one f).symm

private theorem residuallyFinite_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [_root_.Group.ResiduallyFinite H] (e : G ≃* H) : _root_.Group.ResiduallyFinite G :=
  residuallyFinite_of_injective (f := e.toMonoidHom) e.injective

private theorem residuallyFinite_gl_int {n : Type*} [Fintype n] [DecidableEq n] :
    _root_.Group.ResiduallyFinite (Matrix.GeneralLinearGroup n ℤ) := by
  refine _root_.Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg ↦ ?_
  have hmat : (g : Matrix n n ℤ) ≠ 1 := fun h ↦ hg (Units.ext h)
  have hex : ∃ i j : n, (g : Matrix n n ℤ) i j ≠ (1 : Matrix n n ℤ) i j := by
    by_contra h
    push Not at h
    exact hmat (Matrix.ext fun i j ↦ h i j)
  obtain ⟨i, j, hij⟩ := hex
  let d : ℤ := (g : Matrix n n ℤ) i j - (1 : Matrix n n ℤ) i j
  have hd : d ≠ 0 := sub_ne_zero.mpr hij
  let m : ℕ := d.natAbs + 1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  refine ⟨Matrix.GeneralLinearGroup n (ZMod m), inferInstance, inferInstance,
    Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m)), fun hmap ↦ ?_⟩
  have hentry : ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m)) g :
      Matrix n n (ZMod m)) i j) = (1 : Matrix n n (ZMod m)) i j := by
    rw [hmap]
    rfl
  have hcast : ((g : Matrix n n ℤ) i j : ZMod m) = ((1 : Matrix n n ℤ) i j : ZMod m) := by
    simpa [Matrix.GeneralLinearGroup.map, Matrix.map_apply, Matrix.one_apply] using hentry
  have hzero : (d : ZMod m) = 0 := by
    simp only [d, Int.cast_sub, sub_eq_zero, hcast]
  have hdvd : (m : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d m).mp hzero
  have hle : m ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natCast_dvd.mp hdvd)
  omega

private theorem isIntegral_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1) :
    IsIntegral ℤ z :=
  ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn, by simp [hz]⟩

private theorem isIntegral_two_mul_cos_pi_div (m : ℕ) :
    IsIntegral ℤ (2 * Real.cos (Real.pi / m)) := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.cast_zero, div_zero, Real.cos_zero, mul_one]
    simpa using (isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (2 : ℤ)))
  · let θ : ℝ := Real.pi / m
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hpow : ζ ^ (2 * m) = 1 := by
      rw [← Complex.exp_natCast_mul]
      have harg : ((2 * m : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
        simp only [θ, Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_div, Complex.ofReal_natCast]
        field_simp [hm_ne]
      rw [harg, Complex.exp_two_pi_mul_I]
    have h2m : 2 * m ≠ 0 := by omega
    have hζ : IsIntegral ℤ ζ := isIntegral_of_pow_eq_one h2m hpow
    have hζinv : IsIntegral ℤ ζ⁻¹ :=
      isIntegral_of_pow_eq_one h2m (by rw [inv_pow, hpow, inv_one])
    have hsum : IsIntegral ℤ (ζ + ζ⁻¹) := hζ.add hζinv
    have hcos : (algebraMap ℝ ℂ) (2 * Real.cos θ) = ζ + ζ⁻¹ := by
      change ((2 * Real.cos θ : ℝ) : ℂ) = ζ + ζ⁻¹
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
        Complex.cos, ζ, ← Complex.exp_neg]
      ring
    rw [← hcos] at hsum
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ) (B := ℂ)).mp hsum

private theorem residuallyFinite_of_injective_intEnd_of_basis
    {G M ι : Type*} [Group G] [AddCommGroup M] [Finite ι]
    (b : Module.Basis ι ℤ M) {φ : G →* Module.End ℤ M} (hφ : Function.Injective φ) :
    _root_.Group.ResiduallyFinite G := by
  classical
  have := Fintype.ofFinite ι
  let τ : G →* Matrix ι ι ℤ := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp φ
  have hτ : Function.Injective τ := (LinearMap.toMatrixAlgEquiv b).injective.comp hφ
  have hGL : Function.Injective (MonoidHom.toHomUnits τ) := fun _ _ h ↦ hτ (congrArg Units.val h)
  have : _root_.Group.ResiduallyFinite (Matrix.GeneralLinearGroup ι ℤ) := residuallyFinite_gl_int
  exact residuallyFinite_of_injective hGL

private theorem residuallyFinite_of_injective_linearRep
    {G R M : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M]
    {ρ : G →* Module.End R M} (hρ : Function.Injective ρ) :
    _root_.Group.ResiduallyFinite G := by
  classical
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let φ : G →* Module.End ℤ M :=
    { toFun := fun w ↦ (ρ w).toAddMonoidHom.toIntLinearMap
      map_one' := by ext x; simp
      map_mul' := fun w₁ w₂ ↦ by ext x; simp }
  have hφ : Function.Injective φ := by
    intro w₁ w₂ h
    apply hρ
    ext x
    exact LinearMap.congr_fun h x
  exact residuallyFinite_of_injective_intEnd_of_basis (Module.Free.chooseBasis ℤ M) hφ

private theorem isTorsionFree_finsupp_of_subalgebra_real {I : Type*} (R : Subalgebra ℤ ℝ) :
    Module.IsTorsionFree ℤ (I →₀ R) := by
  have hTF_R : Module.IsTorsionFree ℤ R := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun n r hnr ↦ ?_
    have hval : (n : ℝ) * (r : ℝ) = 0 := by
      have := congrArg Subtype.val hnr
      simpa [zsmul_eq_mul] using this
    rcases mul_eq_zero.mp hval with hn | hr
    · exact Or.inl (Int.cast_eq_zero.mp hn)
    · exact Or.inr (Subtype.ext hr)
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun n x hnx ↦ ?_
  by_cases hn : n = 0
  · exact Or.inl hn
  · right
    refine Finsupp.ext fun i ↦ ?_
    have hi := congrArg (fun f : I →₀ R ↦ f i) hnx
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_zero, Pi.zero_apply] at hi
    exact (Module.isTorsionFree_iff_smul_eq_zero.mp hTF_R n (x i) hi).resolve_left hn

end Helpers

/-! ### Residual Finiteness of Finitely Generated Coxeter Groups -/

namespace CoxeterMatrix

/-- Every finitely generated Coxeter group `M.Group` (with finite generating index type `I`) is
residually finite. -/
theorem residuallyFinite_group {I : Type*} [Finite I] (M : _root_.CoxeterMatrix I) :
    _root_.Group.ResiduallyFinite M.Group := by
  classical
  have := Fintype.ofFinite I
  let S : Set ℝ :=
    Set.range fun p : I × I ↦ 2 * M.geometricForm (Finsupp.single p.1 1) (Finsupp.single p.2 1)
  have hS_fin : S.Finite := Set.finite_range _
  have hS_int : ∀ x ∈ S, IsIntegral ℤ x := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only
    rw [_root_.CoxeterMatrix.geometricForm_single_single, one_mul, one_mul, mul_neg]
    exact (isIntegral_two_mul_cos_pi_div (M i j)).neg
  let R := Algebra.adjoin ℤ S
  have hR_fin : Module.Finite ℤ R := Algebra.finite_adjoin_of_finite_of_isIntegral hS_fin hS_int
  have hFun_fin : Module.Finite ℤ (I → R) := Module.Finite.pi
  have hFinsupp_fin : Module.Finite ℤ (I →₀ R) :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite ℤ R I).symm
  have hTF : Module.IsTorsionFree ℤ (I →₀ R) := isTorsionFree_finsupp_of_subalgebra_real R
  let A : Matrix I I R := Matrix.of fun i j ↦
    ⟨2 * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1),
      Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
  have hR_inj : Function.Injective (algebraMap R ℝ) := Subtype.val_injective
  have hA : ∀ i j, algebraMap R ℝ (A i j) =
      2 * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) := fun _ _ ↦ rfl
  exact residuallyFinite_of_injective_linearRep
    (M.toCoxeterSystem.reflectionRepresentation_injective (hR := hR_inj) (hA := hA))

end CoxeterMatrix

namespace CoxeterSystem

/-- Every group `W` admitting a finite-rank Coxeter system `cs : CoxeterSystem M W` is residually
finite. -/
theorem residuallyFinite {I W : Type*} [Finite I] [Group W] {M : _root_.CoxeterMatrix I}
    (cs : _root_.CoxeterSystem M W) : _root_.Group.ResiduallyFinite W :=
  have := CoxeterMatrix.residuallyFinite_group M
  residuallyFinite_of_mulEquiv cs.mulEquiv

end CoxeterSystem

/-! ### Quantitative Finite-Index Normal Subgroup Separation -/

namespace Group

private theorem exists_finiteIndexNormalSubgroup_disjoint_finset
    {G : Type*} [Group G] [_root_.Group.ResiduallyFinite G] (U : Finset G) (h1 : (1 : G) ∉ U) :
    ∃ H : FiniteIndexNormalSubgroup G, ∀ u ∈ U, u ∉ H.toSubgroup := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤, fun _ hu ↦ (Finset.notMem_empty _ hu).elim⟩
  | @insert a s ha ih =>
    have ha1 : a ≠ 1 := fun h ↦ h1 (h ▸ Finset.mem_insert_self a s)
    have hs1 : (1 : G) ∉ s := fun h ↦ h1 (Finset.mem_insert_of_mem h)
    obtain ⟨Ha, hHa⟩ := _root_.Group.exists_finiteIndexNormalSubgroup_notMem a ha1
    obtain ⟨Hs, hHs⟩ := ih hs1
    refine ⟨Ha ⊓ Hs, fun u hu hmem ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hus
    · exact hHa (FiniteIndexNormalSubgroup.mem_toSubgroup_iff.mp hmem.1)
    · exact hHs u hus hmem.2

/-- In any infinite residually finite group `G`, for every finite subset `S` avoiding `1` and every
index threshold `n₀ : ℕ`, there exists a finite-index normal subgroup `H` disjoint from `S` whose
index is at least `n₀`. -/
theorem exists_finiteIndexNormalSubgroup_disjoint_and_le_index
    {G : Type*} [Group G] [_root_.Group.ResiduallyFinite G] [Infinite G]
    (S : Finset G) (h1 : (1 : G) ∉ S) (n₀ : ℕ) :
    ∃ H : FiniteIndexNormalSubgroup G,
      (∀ s ∈ S, s ∉ H.toSubgroup) ∧ n₀ ≤ H.toSubgroup.index := by
  classical
  let T : Finset G := (Finset.range n₀).map (Infinite.natEmbedding G)
  have hT_card : T.card = n₀ := by simp [T]
  let D : Finset G := ((T ×ˢ T).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ p.1⁻¹ * p.2
  have h1D : (1 : G) ∉ D := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, hxy, heq⟩
    have hne : x ≠ y := (Finset.mem_filter.mp hxy).2
    exact hne (inv_mul_eq_one.mp heq)
  have h1F : (1 : G) ∉ S ∪ D := by simp [h1, h1D]
  obtain ⟨H, hH⟩ := exists_finiteIndexNormalSubgroup_disjoint_finset (S ∪ D) h1F
  refine ⟨H, fun s hs ↦ hH s (Finset.mem_union_left D hs), ?_⟩
  have hFinQ : Finite (G ⧸ H.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  let q : T → G ⧸ H.toSubgroup := fun x ↦ (x.val : G ⧸ H.toSubgroup)
  have hq : Function.Injective q := by
    intro x y hxy
    by_contra hne
    have hval : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
    have hmemH : x.val⁻¹ * y.val ∈ H.toSubgroup := QuotientGroup.eq.mp hxy
    have hmemD : x.val⁻¹ * y.val ∈ D :=
      Finset.mem_image.mpr ⟨(x.val, y.val), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨x.property, y.property⟩, hval⟩, rfl⟩
    exact hH _ (Finset.mem_union_right S hmemD) hmemH
  have hle : Nat.card T ≤ Nat.card (G ⧸ H.toSubgroup) := Nat.card_le_card_of_injective q hq
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hT_card] at hle
  exact hle

end Group

/-! ### Residual Finiteness of All Triangle Groups -/

namespace TriangleGroup

open TauCeti.TriangleGroup

private theorem residuallyFinite_multiplicative_int :
    _root_.Group.ResiduallyFinite (Multiplicative ℤ) := by
  refine _root_.Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
  let n : ℤ := Multiplicative.toAdd g
  have hn : n ≠ 0 := fun h ↦ hg (Multiplicative.toAdd.injective h)
  let m : ℕ := n.natAbs + 1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  refine ⟨Multiplicative (ZMod m), inferInstance, inferInstance,
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m)), fun hcast ↦ ?_⟩
  have hzero : (n : ZMod m) = 0 := Multiplicative.ofAdd.injective hcast
  have hdvd : (m : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n m).mp hzero
  have hle : m ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hdvd)
  omega

private theorem residuallyFinite_multiplicative_zmod (n : ℕ) :
    _root_.Group.ResiduallyFinite (Multiplicative (ZMod n)) := by
  by_cases hn : n = 0
  · subst hn
    exact residuallyFinite_multiplicative_int
  · have : NeZero n := ⟨hn⟩
    infer_instance

private theorem residuallyFinite_one (m n : ℕ) :
    _root_.Group.ResiduallyFinite (TauCeti.TriangleGroup 1 m n) := by
  have := residuallyFinite_multiplicative_zmod (Nat.gcd m n)
  exact residuallyFinite_of_mulEquiv (equivCyclic m n)

/-- Every von Dyck triangle group `TauCeti.TriangleGroup a b c` (`a, b, c : ℕ`) is residually
finite. -/
theorem residuallyFinite (a b c : ℕ) :
    _root_.Group.ResiduallyFinite (TauCeti.TriangleGroup a b c) := by
  by_cases ha : a = 1
  · subst ha
    exact residuallyFinite_one b c
  · by_cases hb : b = 1
    · subst hb
      have := residuallyFinite_one c a
      exact residuallyFinite_of_mulEquiv (rotate (a := a) (b := 1) (c := c))
    · by_cases hc : c = 1
      · subst hc
        have := residuallyFinite_one a b
        exact residuallyFinite_of_mulEquiv
          ((rotate (a := a) (b := b) (c := 1)).trans (rotate (a := b) (b := 1) (c := a)))
      · have := CoxeterMatrix.residuallyFinite_group (triangleCoxeterMatrix a b c ha hb hc)
        exact residuallyFinite_of_injective (toReflectionGroup_injective ha hb hc)

/-- For any infinite triangle group `TauCeti.TriangleGroup a b c`, every finite subset `S` avoiding
`1` is disjoint from some finite-index normal subgroup of index at least `n₀`. -/
theorem exists_finiteIndexNormalSubgroup_disjoint_and_le_index
    {a b c : ℕ} (S : Finset (TauCeti.TriangleGroup a b c))
    [Infinite (TauCeti.TriangleGroup a b c)]
    (h1 : (1 : TauCeti.TriangleGroup a b c) ∉ S) (n₀ : ℕ) :
    ∃ H : FiniteIndexNormalSubgroup (TauCeti.TriangleGroup a b c),
      (∀ s ∈ S, s ∉ H.toSubgroup) ∧ n₀ ≤ H.toSubgroup.index := by
  have := residuallyFinite a b c
  exact Group.exists_finiteIndexNormalSubgroup_disjoint_and_le_index S h1 n₀

end TriangleGroup

/-! ### Sanity Examples -/

example :
    _root_.Group.ResiduallyFinite
      (TauCeti.TriangleGroup.triangleCoxeterMatrix 2 3 6
        (by decide) (by decide) (by decide)).Group :=
  CoxeterMatrix.residuallyFinite_group _

example : _root_.Group.ResiduallyFinite (TauCeti.TriangleGroup 2 3 6) :=
  TriangleGroup.residuallyFinite 2 3 6

example : _root_.Group.ResiduallyFinite (TauCeti.TriangleGroup 1 0 0) :=
  TriangleGroup.residuallyFinite 1 0 0

end PaperLib
