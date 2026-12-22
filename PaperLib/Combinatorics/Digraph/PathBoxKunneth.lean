module

public import PaperLib.Combinatorics.Digraph.PathBoxAlternation
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Künneth Theorem, Dimension Formula, and Euler Characteristic for Path Box Products

This module establishes the Künneth direct-sum tensor decomposition
$\Omega_r(P_X \Box P_Y; R) \simeq_R \bigoplus_{p+q=r} \Omega_p(P_X; R) \otimes_R \Omega_q(P_Y; R)$
over any field `R` on top of the corner-deletion alternation in `PathBoxAlternation`, and deduces
the degreewise rank, boundedness, and Euler characteristic product formulas:

1. **Künneth isomorphism**: `boxProdCrossSum`, `boxProdKunnethEquiv`, and
   `exists_sum_invariantCrossProduct` over any field `R`.
2. **Rank, boundedness, and Euler characteristic**: `finrank_invariantSubmodule_boxProd`,
   `finsum_finrank_chainComplex_boxProd`, `PathComplex.HasBoundedInvariant.boxProd`, and
   `PathComplex.eulerChar_boxProd`.

## Literature references

- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Homotopy theory for digraphs*, Pure Appl.
  Math. Q. 10 (2014), no. 4, 619–674.
- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*,
  Comm. Anal. Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*,
  J. Math. Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.boxProdCrossSum`, `PathHomology.boxProdCrossSum_def`,
  `PathHomology.boxProdCrossSum_apply`
- `PathHomology.boxProdKunnethEquiv`, `PathHomology.boxProdKunnethEquiv_symm_apply`,
  `PathHomology.boxProdKunnethEquiv_invariantCrossProduct`
- `PathHomology.exists_sum_invariantCrossProduct`
- `PathHomology.finrank_invariantSubmodule_boxProd`,
  `PathHomology.finsum_finrank_chainComplex_boxProd`,
  `PathHomology.PathComplex.HasBoundedInvariant.boxProd`,
  `PathHomology.PathComplex.eulerChar_boxProd`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace PathHomology

section KunnethDecomposition
open scoped TensorProduct RingTheory.LinearMap
variable {V : Type*} {X : Type u} {Y : Type v}

private theorem mem_range_rTensor_subtype_of_rTensor_eq_zero {R : Type w} [Field R]
    {A B K : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup K] [Module R K] (g : A →ₗ[R] K) {T : A ⊗[R] B}
    (hT : (g.rTensor B) T = 0) :
    T ∈ LinearMap.range ((LinearMap.ker g).subtype.rTensor B) := by
  let U : Submodule R A := LinearMap.ker g
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  have hkerC : LinearMap.ker (g.comp C.subtype) = ⊥ := by
    rw [LinearMap.ker_comp, Submodule.eq_bot_iff]
    intro c hc
    have hmem : (c : A) ∈ U ⊓ C := ⟨hc, c.property⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (g.comp C.subtype) hkerC
  have hid : U.subtype ∘ₗ U.projectionOnto C hC + C.subtype ∘ₗ r ∘ₗ g = LinearMap.id := by
    ext x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.coe_projectionOnto_apply, LinearMap.id_apply]
    have hproj := Submodule.projection_add_projection_eq_self hC x
    have hx' : x - C.projection U hC.symm x = U.projection C hC x :=
      sub_eq_of_eq_add hproj.symm
    have hx_mem : g (x - C.projection U hC.symm x) = 0 :=
      LinearMap.mem_ker.mp (hx' ▸ Submodule.projection_apply_mem _ _)
    have hg_eq : g x = (g.comp C.subtype) ⟨C.projection U hC.symm x,
        Submodule.projection_apply_mem _ _⟩ := (sub_eq_zero.mp (map_sub g _ _ ▸ hx_mem))
    have hrg : (r (g x) : A) = C.projection U hC.symm x := by
      rw [hg_eq, ← LinearMap.comp_apply r (g.comp C.subtype), hr, LinearMap.id_apply]
    rwa [hrg]
  have hT_eq : (U.subtype.rTensor B) ((U.projectionOnto C hC).rTensor B T) = T := by
    have h1 := congrArg (fun f : A →ₗ[R] A ↦ (f.rTensor B) T) hid
    rw [LinearMap.rTensor_add, LinearMap.add_apply, LinearMap.rTensor_comp,
      LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.rTensor_id, LinearMap.id_apply, hT, map_zero, map_zero,
      add_zero] at h1
    exact h1
  exact ⟨(U.projectionOnto C hC).rTensor B T, hT_eq⟩

private theorem mem_range_lTensor_subtype_of_lTensor_eq_zero {R : Type w} [Field R]
    {A B K : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup K] [Module R K] (g : B →ₗ[R] K) {T : A ⊗[R] B}
    (hT : (g.lTensor A) T = 0) :
    T ∈ LinearMap.range ((LinearMap.ker g).subtype.lTensor A) := by
  have hT' : (g.rTensor A) ((TensorProduct.comm R A B) T) = 0 := by
    have hc : (g.rTensor A) ∘ₗ (TensorProduct.comm R A B).toLinearMap =
        (TensorProduct.comm R A K).toLinearMap ∘ₗ (g.lTensor A) := by
      apply TensorProduct.ext'; intro a b; rfl
    rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply, hc, LinearMap.comp_apply, hT,
      map_zero]
  obtain ⟨S, hS⟩ := mem_range_rTensor_subtype_of_rTensor_eq_zero g hT'
  refine ⟨(TensorProduct.comm R (LinearMap.ker g) A) S, ?_⟩
  have h1 := congrArg (TensorProduct.comm R B A) hS
  change (TensorProduct.comm R B A) ((g.ker.subtype.rTensor A) S) =
      (TensorProduct.comm R A B).symm ((TensorProduct.comm R A B) T) at h1
  rw [LinearEquiv.symm_apply_apply] at h1
  rw [← h1]
  generalize S = Z
  induction Z using TensorProduct.inductionOn with
  | tmul b a => rfl
  | add x y hx hy => simp [map_add, hx, hy]

private theorem tensor_map_subtype_injective {R : Type w} [Field R]
    {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (U : Submodule R A) (W : Submodule R B) :
    Function.Injective (U.subtype ⊗ₘ W.subtype) := by
  obtain ⟨s, hs⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨t, ht⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hcomp : (s ⊗ₘ t) ∘ₗ (U.subtype ⊗ₘ W.subtype) = LinearMap.id := by
    rw [← TensorProduct.map_comp, hs, ht, TensorProduct.map_id]
  exact Function.LeftInverse.injective (LinearMap.congr_fun hcomp)

private noncomputable def badBoundary (P : PathComplex V) (R : Type w) [CommRing R] (p' : ℕ) :
    P.allowedSubmodule R (p' + 1) →ₗ[R]
      ({γ : RegularPath V p' // γ ∉ P.allowed p'} →₀ R) :=
  (Finsupp.lcomapDomain (M := R) (R := R) Subtype.val Subtype.val_injective).comp
    ((regularBoundary R V p').comp (P.allowedSubmodule R (p' + 1)).subtype)

private theorem ker_badBoundary (P : PathComplex V) (R : Type w) [CommRing R] (p' : ℕ) :
    LinearMap.ker (badBoundary P R p') =
      (P.invariantSubmodule R (p' + 1)).comap (P.allowedSubmodule R (p' + 1)).subtype := by
  ext u
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    P.mem_invariantSubmodule_succ, and_iff_right u.property, P.mem_allowedSubmodule_iff]
  refine ⟨fun h γ hγ ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun f : {γ : RegularPath V p' // γ ∉ P.allowed p'} →₀ R ↦
        f ⟨γ, hγ⟩) h
    simpa [badBoundary, Finsupp.lcomapDomain_apply] using h1
  · ext ⟨γ, hγ⟩
    simpa [badBoundary, Finsupp.lcomapDomain_apply] using h γ hγ

private theorem boxProdRegEval_regularBoundary_crossProduct {R : Type w} [CommRing R]
    {r' p' q' a b : ℕ} (hpq : p' + q' = r') (hab : a + b = r' + 1)
    (u : RegularPathSpace R X a) (v : RegularPathSpace R Y b) :
    boxProdRegEval R hpq (regularBoundary R (X × Y) r'
      (RegularPathSpace.cast R hab (crossProduct R a b u v))) =
      (if ha : a = p' + 1 then
        have hb : b = q' := by omega
        regularBoundary R X p' (RegularPathSpace.cast R ha u) ⊗ₜ[R]
          RegularPathSpace.cast R hb v
      else 0) +
      (if ha : a = p' then
        have hb : b = q' + 1 := by omega
        (-1 : R) ^ p' • (RegularPathSpace.cast R ha u ⊗ₜ[R]
          regularBoundary R Y q' (RegularPathSpace.cast R hb v))
      else 0) := by
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b' =>
      have h0 := RegularPathSpace.regularBoundary_cast R (by omega : b' = r')
        (RegularPathSpace.cast R (Nat.zero_add (b' + 1)) (crossProduct R 0 (b' + 1) u v))
      rw [RegularPathSpace.cast_cast, regularBoundary_crossProduct_zero_succ R u v,
        RegularPathSpace.cast_cast] at h0
      rw [h0, dite_eq_right (by omega)]; dsimp only
      conv_rhs => rw [zero_add]
      by_cases hp' : (0 : ℕ) = p'
      · subst hp'
        have hbq : b' = q' := by omega
        subst hbq
        simp only [↓reduceDIte, RegularPathSpace.cast_rfl, LinearEquiv.refl_apply,
          boxProdRegEval_crossProduct_eq, pow_zero, one_smul]
      · rw [dite_eq_right hp']
        exact boxProdRegEval_crossProduct_of_ne R hpq (by omega) (Ne.symm hp') _ _
  | succ a' =>
    cases b with
    | zero =>
      have h0 := RegularPathSpace.regularBoundary_cast R (by omega : a' = r')
        (crossProduct R (a' + 1) 0 u v)
      rw [regularBoundary_crossProduct_succ_zero R u v] at h0
      have hne2 : ¬ (a' + 1 = p') := by omega
      rw [h0]; conv_rhs => rhs; rw [dite_eq_right hne2]
      conv_rhs => rw [add_zero]
      by_cases ha' : a' + 1 = p' + 1
      · have hap : a' = p' := by omega
        subst hap
        have hq0 : (0 : ℕ) = q' := by omega
        subst hq0
        simp only [↓reduceDIte, RegularPathSpace.cast_rfl, LinearEquiv.refl_apply,
          boxProdRegEval_crossProduct_eq]
      · rw [dite_eq_right ha']
        exact boxProdRegEval_crossProduct_of_ne R hpq (p' := a') (q' := 0)
          (by omega) (by omega) _ _
    | succ b' =>
      have h0 := RegularPathSpace.regularBoundary_cast R (by omega : a' + 1 + b' = r')
        (crossProduct R (a' + 1) (b' + 1) u v)
      rw [regularBoundary_crossProduct_succ_succ R u v, map_add, map_smul,
        RegularPathSpace.cast_cast] at h0
      rw [h0, map_add, map_smul]; congr 1
      · by_cases ha' : a' + 1 = p' + 1
        · have hap : a' = p' := by omega
          subst hap
          have hbq : b' + 1 = q' := by omega
          subst hbq
          simp only [↓reduceDIte, RegularPathSpace.cast_rfl, LinearEquiv.refl_apply,
            boxProdRegEval_crossProduct_eq]
        · rw [dite_eq_right ha']
          exact boxProdRegEval_crossProduct_of_ne R hpq (p' := a') (q' := b' + 1)
            (by omega) (by omega) _ _
      · by_cases ha' : a' + 1 = p'
        · subst ha'
          have hbq : b' = q' := by omega
          subst hbq
          simp only [↓reduceDIte, RegularPathSpace.cast_rfl, LinearEquiv.refl_apply,
            boxProdRegEval_crossProduct_eq]
        · rw [dite_eq_right ha',
            boxProdRegEval_crossProduct_of_ne R hpq (by omega) (Ne.symm ha') _ _, smul_zero]

private theorem boxProdRegEval_regularBoundary_lift {R : Type w} [CommRing R]
    {r' p' q' a b : ℕ} (hpq : p' + q' = r') (hab : a + b = r' + 1)
    (T : RegularPathSpace R X a ⊗[R] RegularPathSpace R Y b) :
    boxProdRegEval R hpq (regularBoundary R (X × Y) r'
      (RegularPathSpace.cast R hab (TensorProduct.lift (crossProduct R a b) T))) =
      (if ha : a = p' + 1 then
        have hb : b = q' := by omega
        ((regularBoundary R X p').rTensor (RegularPathSpace R Y q'))
          (((RegularPathSpace.cast R ha).toLinearMap ⊗ₘ
            (RegularPathSpace.cast R hb).toLinearMap) T)
      else 0) +
      (if ha : a = p' then
        have hb : b = q' + 1 := by omega
        (-1 : R) ^ p' • ((regularBoundary R Y q').lTensor (RegularPathSpace R X p'))
          (((RegularPathSpace.cast R ha).toLinearMap ⊗ₘ
            (RegularPathSpace.cast R hb).toLinearMap) T)
      else 0) := by
  induction T using TensorProduct.inductionOn with
  | tmul u v =>
    simpa [TensorProduct.lift.tmul] using
      boxProdRegEval_regularBoundary_crossProduct hpq hab u v
  | add _ _ hx hy =>
    simp only [map_add, hx, hy]
    split_ifs <;> try simp only [smul_add]
    all_goals abel

private theorem tensorMap_cast_boxProdRegEval {R : Type w} [CommRing R] {a b a' b' r : ℕ}
    (hab : a + b = r) (ha : a = a') (hb : b = b') (hab' : a' + b' = r)
    (w : RegularPathSpace R (X × Y) r) :
    ((RegularPathSpace.cast R ha).toLinearMap ⊗ₘ
      (RegularPathSpace.cast R hb).toLinearMap) (boxProdRegEval R hab w) =
      boxProdRegEval R hab' w := by
  subst ha hb; simp [RegularPathSpace.cast_rfl]

private theorem boxProdRegEval_regularBoundary_eval {PX : PathComplex X}
    {PY : PathComplex Y} (R : Type w) [CommRing R] {r' p' q' : ℕ} (hpq : p' + q' = r')
    (w : (PX.boxProd PY).invariantSubmodule R (r' + 1)) :
    boxProdRegEval R hpq (regularBoundary R (X × Y) r' w.val) =
      ((regularBoundary R X p').rTensor (RegularPathSpace R Y q'))
        (boxProdRegEval R (by omega : (p' + 1) + q' = r' + 1) w.val) +
      (-1 : R) ^ p' • ((regularBoundary R Y q').lTensor (RegularPathSpace R X p'))
        (boxProdRegEval R (by omega : p' + (q' + 1) = r' + 1) w.val) := by
  have hw := congrArg (fun z ↦ boxProdRegEval R hpq (regularBoundary R (X × Y) r' z))
    (eq_sum_lift_crossProduct_boxProdRegEval R (r' + 1) w)
  rw [map_sum, map_sum] at hw
  have hterm (k : Fin (r' + 2)) :
      boxProdRegEval R hpq (regularBoundary R (X × Y) r' (RegularPathSpace.cast R
        (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt))
        (TensorProduct.lift (crossProduct R k.val (r' + 1 - k.val))
          (boxProdRegEval R (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) w.val)))) =
      (if k = ⟨p' + 1, by omega⟩ then
        ((regularBoundary R X p').rTensor (RegularPathSpace R Y q'))
          (boxProdRegEval R (by omega : (p' + 1) + q' = r' + 1) w.val) else 0) +
      (if k = ⟨p', by omega⟩ then
        (-1 : R) ^ p' • ((regularBoundary R Y q').lTensor (RegularPathSpace R X p'))
          (boxProdRegEval R (by omega : p' + (q' + 1) = r' + 1) w.val) else 0) := by
    rw [boxProdRegEval_regularBoundary_lift hpq _ _]
    congr 1
    · by_cases hk : k = ⟨p' + 1, by omega⟩
      · have hk1 : k.val = p' + 1 := congrArg Fin.val hk
        rw [dite_eq_left hk1, ite_eq_left hk]; dsimp only
        rw [tensorMap_cast_boxProdRegEval]
      · have hne : k.val ≠ p' + 1 := fun h ↦ hk (Fin.ext h)
        rw [dite_eq_right hne, ite_eq_right hk]
    · by_cases hk : k = ⟨p', by omega⟩
      · have hk1 : k.val = p' := congrArg Fin.val hk
        rw [dite_eq_left hk1, ite_eq_left hk]; dsimp only
        rw [tensorMap_cast_boxProdRegEval]
      · have hne : k.val ≠ p' := fun h ↦ hk (Fin.ext h)
        rw [dite_eq_right hne, ite_eq_right hk]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq'] at hw
  simpa only [Finset.mem_univ, ↓reduceIte] using hw

private theorem lcomapDomain_rTensor_allowed_eq_zero {P : PathComplex X}
    (R : Type w) [CommRing R] (p' : ℕ) {B : Type*} [AddCommGroup B] [Module R B]
    (T : P.allowedSubmodule R p' ⊗[R] B) :
    ((Finsupp.lcomapDomain (M := R) (R := R) (Subtype.val :
        {γ : RegularPath X p' // γ ∉ P.allowed p'} → RegularPath X p')
        Subtype.val_injective).rTensor B)
      (((P.allowedSubmodule R p').subtype.rTensor B) T) = 0 := by
  induction T using TensorProduct.inductionOn with
  | tmul u b =>
    have hu0 : Finsupp.lcomapDomain (M := R) (R := R) (Subtype.val :
        {γ : RegularPath X p' // γ ∉ P.allowed p'} → RegularPath X p')
        Subtype.val_injective u.val = 0 := by
      ext ⟨γ, hγ⟩
      have h := congrFun (congrArg DFunLike.coe (Finsupp.lcomapDomain_apply
        (Subtype.val : {γ : RegularPath X p' // γ ∉ P.allowed p'} → RegularPath X p')
        Subtype.val_injective u.val (M := R) (R := R))) ⟨γ, hγ⟩
      rw [h, Finsupp.comapDomain_apply, P.mem_allowedSubmodule_iff.mp u.property γ hγ]; rfl
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Submodule.coe_subtype, hu0,
      TensorProduct.zero_tmul]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

private theorem lcomapDomain_lTensor_allowed_eq_zero {P : PathComplex Y}
    (R : Type w) [CommRing R] (q' : ℕ) {A : Type*} [AddCommGroup A] [Module R A]
    (T : A ⊗[R] P.allowedSubmodule R q') :
    ((Finsupp.lcomapDomain (M := R) (R := R) (Subtype.val :
        {γ : RegularPath Y q' // γ ∉ P.allowed q'} → RegularPath Y q')
        Subtype.val_injective).lTensor A)
      (((P.allowedSubmodule R q').subtype.lTensor A) T) = 0 := by
  induction T using TensorProduct.inductionOn with
  | tmul a v =>
    have hv0 : Finsupp.lcomapDomain (M := R) (R := R) (Subtype.val :
        {γ : RegularPath Y q' // γ ∉ P.allowed q'} → RegularPath Y q')
        Subtype.val_injective v.val = 0 := by
      ext ⟨γ, hγ⟩
      have h := congrFun (congrArg DFunLike.coe (Finsupp.lcomapDomain_apply
        (Subtype.val : {γ : RegularPath Y q' // γ ∉ P.allowed q'} → RegularPath Y q')
        Subtype.val_injective v.val (M := R) (R := R))) ⟨γ, hγ⟩
      rw [h, Finsupp.comapDomain_apply, P.mem_allowedSubmodule_iff.mp v.property γ hγ]; rfl
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Submodule.coe_subtype, hv0,
      TensorProduct.tmul_zero]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

private theorem tensor_map_eq_rTensor_lTensor {R : Type w} [CommRing R]
    {A A' B B' : Type*} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
    (f : A →ₗ[R] A') (g : B →ₗ[R] B') :
    f ⊗ₘ g = f.rTensor B' ∘ₗ g.lTensor A ∧ f ⊗ₘ g = g.lTensor A' ∘ₗ f.rTensor B :=
  ⟨TensorProduct.ext' fun _ _ ↦ rfl, TensorProduct.ext' fun _ _ ↦ rfl⟩

private theorem lTensor_comp_map_comm {R : Type w} [CommRing R]
    {A A' B B' C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] A') (g : B →ₗ[R] B') (h : B' →ₗ[R] C) :
    h.lTensor A' ∘ₗ (f ⊗ₘ g) = f.rTensor C ∘ₗ (h ∘ₗ g).lTensor A :=
  TensorProduct.ext' fun _ _ ↦ rfl

private theorem rTensor_comp_map_comm {R : Type w} [CommRing R]
    {A A' B B' C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] A') (g : B →ₗ[R] B') (h : A' →ₗ[R] C) :
    h.rTensor B' ∘ₗ (f ⊗ₘ g) = g.lTensor C ∘ₗ (h ∘ₗ f).rTensor B :=
  TensorProduct.ext' fun _ _ ↦ rfl

private theorem boxProdRegEval_mem_range_map_invariant {PX : PathComplex X}
    {PY : PathComplex Y} (R : Type w) [Field R] {p q r : ℕ} (h : p + q = r)
    (w : (PX.boxProd PY).invariantSubmodule R r) :
    boxProdRegEval R h w.val ∈ LinearMap.range
      ((PX.invariantSubmodule R p).subtype ⊗ₘ (PY.invariantSubmodule R q).subtype) := by
  classical
  have hwA : w.val ∈ (PX.boxProd PY).allowedSubmodule R r :=
    (PX.boxProd PY).invariantSubmodule_le_allowedSubmodule R r w.property
  obtain ⟨E0, hE0⟩ := boxProdRegEval_mem_range_map_allowed R h ⟨w.val, hwA⟩
  have hstep1 : ∃ E1 : PX.invariantSubmodule R p ⊗[R] PY.allowedSubmodule R q,
      ((PX.invariantSubmodule R p).subtype ⊗ₘ (PY.allowedSubmodule R q).subtype) E1 =
        boxProdRegEval R h w.val := by
    cases p with
    | zero =>
      let e0 := LinearEquiv.ofEq (PX.allowedSubmodule R 0) (PX.invariantSubmodule R 0)
        (PX.invariantSubmodule_zero R).symm
      refine ⟨(e0.toLinearMap.rTensor (PY.allowedSubmodule R q)) E0, ?_⟩
      rw [← hE0, ← LinearMap.comp_apply]
      congr 1; apply TensorProduct.ext'; intro _ _; rfl
    | succ p' =>
      cases r with
      | zero => omega
      | succ r' =>
        have hbd_in : regularBoundary R (X × Y) r' w.val ∈ (PX.boxProd PY).allowedSubmodule R r' :=
          ((PX.boxProd PY).mem_invariantSubmodule_succ.mp w.property).2
        obtain ⟨B, hB⟩ := boxProdRegEval_mem_range_map_allowed R (by omega : p' + q = r')
          ⟨regularBoundary R (X × Y) r' w.val, hbd_in⟩
        obtain ⟨EA0, hEA0⟩ := boxProdRegEval_mem_range_map_allowed R
          (by omega : p' + (q + 1) = r' + 1) ⟨w.val, hwA⟩
        let lcomapX := Finsupp.lcomapDomain (M := R) (R := R) (Subtype.val :
          {γ : RegularPath X p' // γ ∉ PX.allowed p'} → RegularPath X p') Subtype.val_injective
        let badMap := lcomapX.rTensor (RegularPathSpace R Y q)
        have hbad_zero : badMap (boxProdRegEval R (by omega : p' + q = r')
            (regularBoundary R (X × Y) r' w.val)) = 0 := by
          rw [← hB, (tensor_map_eq_rTensor_lTensor _ _).1]
          exact lcomapDomain_rTensor_allowed_eq_zero R p' _
        have hbad_second : badMap ((-1 : R) ^ p' •
            ((regularBoundary R Y q).lTensor (RegularPathSpace R X p'))
              (boxProdRegEval R (by omega : p' + (q + 1) = r' + 1) w.val)) = 0 := by
          rw [map_smul, ← hEA0, ← LinearMap.comp_apply (f := badMap), ← LinearMap.comp_apply,
            LinearMap.comp_assoc, lTensor_comp_map_comm, ← LinearMap.comp_assoc,
            LinearMap.comp_apply, LinearMap.comp_apply, lcomapDomain_rTensor_allowed_eq_zero,
            smul_zero]
        rw [boxProdRegEval_regularBoundary_eval R (by omega : p' + q = r') w, map_add,
          hbad_second, add_zero] at hbad_zero
        have hbad_E0 : ((badBoundary PX R p').rTensor (PY.allowedSubmodule R q)) E0 = 0 := by
          obtain ⟨t, ht⟩ := (PY.allowedSubmodule R q).subtype.exists_leftInverse_of_injective
            (PY.allowedSubmodule R q).ker_subtype
          have hinj : Function.Injective (LinearMap.id (R := R)
              (M := {γ : RegularPath X p' // γ ∉ PX.allowed p'} →₀ R) ⊗ₘ
              (PY.allowedSubmodule R q).subtype) := by
            have hcomp : (LinearMap.id ⊗ₘ t) ∘ₗ (LinearMap.id (R := R)
                (M := {γ : RegularPath X p' // γ ∉ PX.allowed p'} →₀ R) ⊗ₘ
                (PY.allowedSubmodule R q).subtype) = LinearMap.id := by
              rw [← TensorProduct.map_comp, LinearMap.id_comp, ht, TensorProduct.map_id]
            exact fun a b hab ↦ by
              have h2 := congrArg (LinearMap.id ⊗ₘ t) hab
              simpa [← LinearMap.comp_apply, hcomp] using h2
          apply hinj; rw [map_zero, ← hbad_zero]
          have h1 : (LinearMap.id ⊗ₘ (PY.allowedSubmodule R q).subtype)
              (((badBoundary PX R p').rTensor (PY.allowedSubmodule R q)) E0) =
              badMap (((regularBoundary R X p').rTensor (RegularPathSpace R Y q))
                (((PX.allowedSubmodule R (p' + 1)).subtype ⊗ₘ
                  (PY.allowedSubmodule R q).subtype) E0)) := by
            generalize E0 = Z0
            induction Z0 using TensorProduct.inductionOn with
            | tmul _ _ => rfl
            | add _ _ hx hy => simp only [map_add, hx, hy]
          rw [h1, hE0]
        obtain ⟨E1', hE1'⟩ := mem_range_rTensor_subtype_of_rTensor_eq_zero (badBoundary PX R p')
          hbad_E0
        let liftX : LinearMap.ker (badBoundary PX R p') →ₗ[R]
            PX.invariantSubmodule R (p' + 1) :=
          { toFun := fun u ↦ ⟨u.val.val, by
              have hu : u.val ∈ (PX.invariantSubmodule R (p' + 1)).comap
                  (PX.allowedSubmodule R (p' + 1)).subtype := by
                rw [← ker_badBoundary]; exact u.property
              exact hu⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        refine ⟨(liftX.rTensor (PY.allowedSubmodule R q)) E1', ?_⟩
        rw [← hE0, ← hE1', ← LinearMap.comp_apply, ← LinearMap.comp_apply]
        congr 1; exact TensorProduct.ext' fun _ _ ↦ rfl
  obtain ⟨E1, hE1⟩ := hstep1
  cases q with
  | zero =>
    let e0 := LinearEquiv.ofEq (PY.allowedSubmodule R 0) (PY.invariantSubmodule R 0)
      (PY.invariantSubmodule_zero R).symm
    refine ⟨(e0.toLinearMap.lTensor (PX.invariantSubmodule R p)) E1, ?_⟩
    rw [← hE1, ← LinearMap.comp_apply]; congr 1; exact TensorProduct.ext' fun _ _ ↦ rfl
  | succ q' =>
    cases r with
    | zero => omega
    | succ r' =>
      have hbd_in : regularBoundary R (X × Y) r' w.val ∈ (PX.boxProd PY).allowedSubmodule R r' :=
        ((PX.boxProd PY).mem_invariantSubmodule_succ.mp w.property).2
      obtain ⟨B, hB⟩ := boxProdRegEval_mem_range_map_allowed R (by omega : p + q' = r')
        ⟨regularBoundary R (X × Y) r' w.val, hbd_in⟩
      obtain ⟨EA1, hEA1⟩ := boxProdRegEval_mem_range_map_allowed R
        (by omega : (p + 1) + q' = r' + 1) ⟨w.val, hwA⟩
      let lcomapY := Finsupp.lcomapDomain (M := R) (R := R) (Subtype.val :
        {γ : RegularPath Y q' // γ ∉ PY.allowed q'} → RegularPath Y q') Subtype.val_injective
      let badMapY := lcomapY.lTensor (RegularPathSpace R X p)
      have hbad_zero : badMapY (boxProdRegEval R (by omega : p + q' = r')
          (regularBoundary R (X × Y) r' w.val)) = 0 := by
        rw [← hB, (tensor_map_eq_rTensor_lTensor _ _).2]
        exact lcomapDomain_lTensor_allowed_eq_zero R q' _
      have hbad_first : badMapY (((regularBoundary R X p).rTensor (RegularPathSpace R Y q'))
          (boxProdRegEval R (by omega : (p + 1) + q' = r' + 1) w.val)) = 0 := by
        rw [← hEA1, ← LinearMap.comp_apply (f := badMapY), ← LinearMap.comp_apply,
          LinearMap.comp_assoc, rTensor_comp_map_comm, ← LinearMap.comp_assoc,
          LinearMap.comp_apply, LinearMap.comp_apply, lcomapDomain_lTensor_allowed_eq_zero]
      rw [boxProdRegEval_regularBoundary_eval R (by omega : p + q' = r') w, map_add,
        hbad_first, zero_add, map_smul] at hbad_zero
      have hunit : (-1 : R) ^ p ≠ 0 := by
        rcases neg_one_pow_eq_or R p with h1 | h1 <;> simp [h1]
      have hbad_zero' := (smul_eq_zero_iff_right hunit).mp hbad_zero
      have hbad_E1 : ((badBoundary PY R q').lTensor (PX.invariantSubmodule R p)) E1 = 0 := by
        obtain ⟨s, hs⟩ := (PX.invariantSubmodule R p).subtype.exists_leftInverse_of_injective
          (PX.invariantSubmodule R p).ker_subtype
        have hinj : Function.Injective ((PX.invariantSubmodule R p).subtype ⊗ₘ
            LinearMap.id (R := R)
              (M := {γ : RegularPath Y q' // γ ∉ PY.allowed q'} →₀ R)) := by
          have hcomp : (s ⊗ₘ LinearMap.id) ∘ₗ ((PX.invariantSubmodule R p).subtype ⊗ₘ
              LinearMap.id (R := R)
                (M := {γ : RegularPath Y q' // γ ∉ PY.allowed q'} →₀ R)) = LinearMap.id := by
            rw [← TensorProduct.map_comp, hs, LinearMap.id_comp, TensorProduct.map_id]
          exact fun a b hab ↦ by
            have h2 := congrArg (s ⊗ₘ LinearMap.id) hab
            simpa [← LinearMap.comp_apply, hcomp] using h2
        apply hinj; rw [map_zero, ← hbad_zero']
        have hL : ((PX.invariantSubmodule R p).subtype ⊗ₘ LinearMap.id)
            (((badBoundary PY R q').lTensor (PX.invariantSubmodule R p)) E1) =
            badMapY (((regularBoundary R Y q').lTensor (RegularPathSpace R X p))
              (((PX.invariantSubmodule R p).subtype ⊗ₘ
                (PY.allowedSubmodule R (q' + 1)).subtype) E1)) := by
          generalize E1 = Z1
          induction Z1 using TensorProduct.inductionOn with
          | tmul _ _ => rfl
          | add _ _ hx hy => simp only [map_add, hx, hy]
        rw [hL, hE1]
      obtain ⟨E2', hE2'⟩ := mem_range_lTensor_subtype_of_lTensor_eq_zero (badBoundary PY R q')
        hbad_E1
      let liftY : LinearMap.ker (badBoundary PY R q') →ₗ[R]
          PY.invariantSubmodule R (q' + 1) :=
        { toFun := fun v ↦ ⟨v.val.val, by
            have hv : v.val ∈ (PY.invariantSubmodule R (q' + 1)).comap
                (PY.allowedSubmodule R (q' + 1)).subtype := by
              rw [← ker_badBoundary]; exact v.property
            exact hv⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      refine ⟨(liftY.lTensor (PX.invariantSubmodule R p)) E2', ?_⟩
      rw [← hE1, ← hE2', ← LinearMap.comp_apply, ← LinearMap.comp_apply]
      congr 1; exact TensorProduct.ext' fun _ _ ↦ rfl

/-- Direct sum cross-product map from
$\bigoplus_{p+q=r} \Omega_p(P_X; R) \otimes_R \Omega_q(P_Y; R)$
into $\Omega_r(P_X \Box P_Y; R)$ over any commutative ring `R`. -/
noncomputable def boxProdCrossSum (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [CommRing R] (r : ℕ) :
    (∀ p : Fin (r + 1),
      PX.invariantSubmodule R p.val ⊗[R] PY.invariantSubmodule R (r - p.val)) →ₗ[R]
      (PX.boxProd PY).invariantSubmodule R r :=
  ∑ p : Fin (r + 1),
    ((PX.boxProd PY).invariantCast R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).toLinearMap ∘ₗ
      TensorProduct.lift (invariantCrossProduct PX PY R p.val (r - p.val)) ∘ₗ
      LinearMap.proj p

theorem boxProdCrossSum_def (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [CommRing R] (r : ℕ) :
    boxProdCrossSum PX PY R r =
      ∑ p : Fin (r + 1),
        ((PX.boxProd PY).invariantCast R
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).toLinearMap ∘ₗ
        TensorProduct.lift (invariantCrossProduct PX PY R p.val (r - p.val)) ∘ₗ
        LinearMap.proj p := by rfl

@[simp] theorem boxProdCrossSum_apply (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [CommRing R] (r : ℕ)
    (f : ∀ p : Fin (r + 1),
      PX.invariantSubmodule R p.val ⊗[R] PY.invariantSubmodule R (r - p.val)) :
    boxProdCrossSum PX PY R r f =
      ∑ p : Fin (r + 1),
        (PX.boxProd PY).invariantCast R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))
          (TensorProduct.lift (invariantCrossProduct PX PY R p.val (r - p.val)) (f p)) := by
  simp [boxProdCrossSum]

private theorem boxProdCrossSum_bijective (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [Field R] (r : ℕ) :
    Function.Bijective (boxProdCrossSum PX PY R r) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro f hf
    ext p
    have hp_val := congrArg (fun w : (PX.boxProd PY).invariantSubmodule R r ↦
      boxProdRegEval R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) w.val) hf
    change boxProdRegEval R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))
        (boxProdCrossSum PX PY R r f).val =
      boxProdRegEval R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) (0 : RegularPathSpace R _ r)
      at hp_val
    rw [map_zero, boxProdCrossSum_apply, Submodule.coe_sum, map_sum,
      Finset.sum_eq_single p] at hp_val
    · have hincl : ((PX.invariantSubmodule R p.val).subtype ⊗ₘ
          (PY.invariantSubmodule R (r - p.val)).subtype) (f p) =
          boxProdRegEval R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))
            ((PX.boxProd PY).invariantCast R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))
              (TensorProduct.lift
                (invariantCrossProduct PX PY R p.val (r - p.val)) (f p))).val := by
        generalize f p = Z; induction Z using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
      rw [← hincl] at hp_val
      exact tensor_map_subtype_injective (PX.invariantSubmodule R p.val)
        (PY.invariantSubmodule R (r - p.val)) (hp_val.trans (map_zero _).symm)
    · intro p' _ hp'
      generalize f p' = Z
      induction Z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.lift.tmul, PathComplex.invariantCast_coe,
          invariantCrossProduct_coe]
        exact boxProdRegEval_crossProduct_of_ne R _ _ (fun h ↦ hp' (Fin.ext h.symm)) u.val v.val
      | add x y hx hy =>
        rw [PathComplex.invariantCast_coe, map_add, Submodule.coe_add, map_add, map_add]
        simp only [PathComplex.invariantCast_coe] at hx hy
        rw [hx, hy, add_zero]
    · intro hp0; exact absurd (Finset.mem_univ p) hp0
  · intro w
    have hmem (p : Fin (r + 1)) := boxProdRegEval_mem_range_map_invariant R
      (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) w
    choose f hf using hmem
    refine ⟨f, Subtype.ext ?_⟩
    rw [boxProdCrossSum_apply, Submodule.coe_sum]
    have hterm : ∀ p : Fin (r + 1),
        ((PX.boxProd PY).invariantCast R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))
          (TensorProduct.lift (invariantCrossProduct PX PY R p.val (r - p.val)) (f p))).val =
        RegularPathSpace.cast R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))
          (TensorProduct.lift (crossProduct R p.val (r - p.val))
            (boxProdRegEval R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) w.val)) := by
      intro p; rw [PathComplex.invariantCast_coe]; congr 1; rw [← hf p]
      generalize f p = Z; induction Z using TensorProduct.inductionOn with
      | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
    exact (eq_sum_lift_crossProduct_boxProdRegEval R r w).symm

/-- Künneth chain-level isomorphism over a field `R`:
$\Omega_r(P_X \Box P_Y; R) \simeq_R \prod_{p=0}^r \Omega_p(P_X; R) \otimes_R \Omega_{r-p}(P_Y; R)$.
-/
noncomputable def boxProdKunnethEquiv (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [Field R] (r : ℕ) :
    (PX.boxProd PY).invariantSubmodule R r ≃ₗ[R]
      (∀ p : Fin (r + 1), PX.invariantSubmodule R p.val ⊗[R] PY.invariantSubmodule R (r - p.val)) :=
  (LinearEquiv.ofBijective (boxProdCrossSum PX PY R r) (boxProdCrossSum_bijective PX PY R r)).symm

@[simp] theorem boxProdKunnethEquiv_symm_apply (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [Field R] (r : ℕ)
    (f : ∀ p : Fin (r + 1),
      PX.invariantSubmodule R p.val ⊗[R] PY.invariantSubmodule R (r - p.val)) :
    (boxProdKunnethEquiv PX PY R r).symm f = boxProdCrossSum PX PY R r f :=
  LinearEquiv.ofBijective_apply (boxProdCrossSum PX PY R r)
    (hf := boxProdCrossSum_bijective PX PY R r) f

theorem boxProdKunnethEquiv_invariantCrossProduct (PX : PathComplex X)
    (PY : PathComplex Y) (R : Type w) [Field R] {p q r : ℕ} (h : p + q = r)
    (u : PX.invariantSubmodule R p) (v : PY.invariantSubmodule R q) (k : Fin (r + 1)) :
    boxProdKunnethEquiv PX PY R r
      ((PX.boxProd PY).invariantCast R h (invariantCrossProduct PX PY R p q u v)) k =
      if hk : k.val = p then
        (PX.invariantCast R hk.symm u) ⊗ₜ[R]
          (PY.invariantCast R (by omega : q = r - k.val) v)
      else 0 := by
  classical
  let f₀ : ∀ k : Fin (r + 1),
      PX.invariantSubmodule R k.val ⊗[R] PY.invariantSubmodule R (r - k.val) :=
    fun k ↦ if hk : k.val = p then
      (PX.invariantCast R hk.symm u) ⊗ₜ[R] (PY.invariantCast R (by omega : q = r - k.val) v)
    else 0
  suffices hwhole : boxProdKunnethEquiv PX PY R r
      ((PX.boxProd PY).invariantCast R h (invariantCrossProduct PX PY R p q u v)) = f₀ from
    congrFun hwhole k
  apply (boxProdKunnethEquiv PX PY R r).symm.injective
  rw [LinearEquiv.symm_apply_apply, boxProdKunnethEquiv_symm_apply, boxProdCrossSum_apply]
  let p₀ : Fin (r + 1) := ⟨p, by omega⟩
  rw [Finset.sum_eq_single p₀]
  · simp only [f₀, p₀, ↓reduceDIte]
    apply Subtype.ext
    have hq0 : q = r - p := by omega
    subst hq0; simp
  · intro m _ hmne; simp [f₀, show m.val ≠ p from fun hmp ↦ hmne (Fin.ext hmp)]
  · intro hp0; exact absurd (Finset.mem_univ p₀) hp0

/-- Over a field `R`, every $\partial$-invariant $r$-chain on $P_X \Box P_Y$ is a finite sum of
invariant cross products $u_i \times v_i$ with $p_i + q_i = r$. -/
theorem exists_sum_invariantCrossProduct {PX : PathComplex X} {PY : PathComplex Y}
    {R : Type w} [Field R] {r : ℕ} (w : (PX.boxProd PY).invariantSubmodule R r) :
    ∃ (n : ℕ) (p q : Fin n → ℕ) (hpq : ∀ i, p i + q i = r)
      (u : ∀ i, PX.invariantSubmodule R (p i)) (v : ∀ i, PY.invariantSubmodule R (q i)),
      w = ∑ i : Fin n, (PX.boxProd PY).invariantCast R (hpq i)
        (invariantCrossProduct PX PY R (p i) (q i) (u i) (v i)) := by
  have hw := (boxProdKunnethEquiv PX PY R r).symm_apply_apply w
  rw [boxProdKunnethEquiv_symm_apply, boxProdCrossSum_apply] at hw
  have hcomp : ∀ k : Fin (r + 1),
      ∃ (n : ℕ) (u : Fin n → PX.invariantSubmodule R k.val)
        (v : Fin n → PY.invariantSubmodule R (r - k.val)),
        boxProdKunnethEquiv PX PY R r w k = ∑ i : Fin n, u i ⊗ₜ[R] v i := by
    intro k
    induction boxProdKunnethEquiv PX PY R r w k using TensorProduct.inductionOn with
    | tmul a b => exact ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩
    | add _ _ hx hy =>
      obtain ⟨nx, ux, vx, hxf⟩ := hx; obtain ⟨ny, uy, vy, hyf⟩ := hy
      refine ⟨nx + ny, Fin.append ux uy, Fin.append vx vy, ?_⟩
      rw [hxf, hyf, Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp
  choose nk uk vk hfk using hcomp
  let eqv := Fintype.equivFin (Σ k : Fin (r + 1), Fin (nk k))
  refine ⟨Fintype.card (Σ k : Fin (r + 1), Fin (nk k)),
    fun i ↦ (eqv.symm i).1.val, fun i ↦ r - (eqv.symm i).1.val,
    fun i ↦ Nat.add_sub_of_le (Nat.le_of_lt_succ (eqv.symm i).1.isLt),
    fun i ↦ uk (eqv.symm i).1 (eqv.symm i).2, fun i ↦ vk (eqv.symm i).1 (eqv.symm i).2, ?_⟩
  conv_lhs => rw [← hw]
  symm
  rw [Fintype.sum_equiv eqv.symm _ (fun s : Σ k : Fin (r + 1), Fin (nk k) ↦
    (PX.boxProd PY).invariantCast R (Nat.add_sub_of_le (Nat.le_of_lt_succ s.1.isLt))
      (invariantCrossProduct PX PY R s.1.val (r - s.1.val) (uk s.1 s.2) (vk s.1 s.2)))
    (fun _ ↦ rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hfk k, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

end KunnethDecomposition

section RankAndEuler
open scoped TensorProduct
variable {X : Type u} {Y : Type v}

/-- Degreewise dimension formula for the box-product $\partial$-invariant chain spaces over a
field `R` when `X` and `Y` are finite:
$\dim_R \Omega_r(P_X \Box P_Y; R) =
\sum_{p=0}^r \dim_R \Omega_p(P_X; R) \cdot \dim_R \Omega_{r-p}(P_Y; R)$. -/
theorem finrank_invariantSubmodule_boxProd (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [Field R] [Finite X] [Finite Y] (r : ℕ) :
    Module.finrank R ((PX.boxProd PY).invariantSubmodule R r) =
      ∑ p ∈ Finset.range (r + 1),
        Module.finrank R (PX.invariantSubmodule R p) *
          Module.finrank R (PY.invariantSubmodule R (r - p)) := by
  have hfin : ∀ p : Fin (r + 1),
      Module.Finite R (PX.invariantSubmodule R p.val ⊗[R] PY.invariantSubmodule R (r - p.val)) :=
    fun p ↦ inferInstance
  have hfree : ∀ p : Fin (r + 1),
      Module.Free R (PX.invariantSubmodule R p.val ⊗[R] PY.invariantSubmodule R (r - p.val)) :=
    fun p ↦ Module.Free.of_divisionRing _ _
  rw [(boxProdKunnethEquiv PX PY R r).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_tensorProduct]
  exact Fin.sum_univ_eq_sum_range
    (fun p ↦ Module.finrank R (PX.invariantSubmodule R p) *
      Module.finrank R (PY.invariantSubmodule R (r - p))) (r + 1)

/-- `ℤ`-graded chain-complex rank convolution formula for `PX.boxProd PY` over a field `R` when
`X` and `Y` are finite. -/
theorem finsum_finrank_chainComplex_boxProd (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [Field R] [Finite X] [Finite Y] (r : ℤ) :
    Module.finrank R (((PX.boxProd PY).chainComplex R).X r) =
      ∑ᶠ p : ℤ,
        Module.finrank R ((PX.chainComplex R).X p) *
          Module.finrank R ((PY.chainComplex R).X (r - p)) := by
  cases r with
  | negSucc k =>
    have hsub : Subsingleton (((PX.boxProd PY).chainComplex R).X (Int.negSucc k)) :=
      (PX.boxProd PY).subsingleton_chainComplex_X_of_lt_zero R (Int.negSucc_lt_zero k)
    rw [Module.finrank_zero_of_subsingleton]; symm
    refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
    cases p with
    | negSucc j =>
      have : Subsingleton ((PX.chainComplex R).X (Int.negSucc j)) :=
        PX.subsingleton_chainComplex_X_of_lt_zero R (Int.negSucc_lt_zero j)
      simp [Module.finrank_zero_of_subsingleton]
    | ofNat m =>
      have : Subsingleton ((PY.chainComplex R).X (Int.negSucc k - (m : ℤ))) :=
        PY.subsingleton_chainComplex_X_of_lt_zero R (by omega)
      simp [Module.finrank_zero_of_subsingleton]
  | ofNat n =>
    let g : ℤ → ℕ := fun p ↦
      Module.finrank R ((PX.chainComplex R).X p) *
        Module.finrank R ((PY.chainComplex R).X ((n : ℤ) - p))
    have hsupp : Function.support g ⊆ (Finset.range (n + 1)).image (Int.ofNat : ℕ → ℤ) := by
      intro p hp; rw [Function.mem_support] at hp
      cases p with
      | negSucc j =>
        have : Subsingleton ((PX.chainComplex R).X (Int.negSucc j)) :=
          PX.subsingleton_chainComplex_X_of_lt_zero R (Int.negSucc_lt_zero j)
        exact absurd (by simp [g, Module.finrank_zero_of_subsingleton]) hp
      | ofNat m =>
        rw [Finset.coe_image, Finset.coe_range, Set.mem_image]
        refine ⟨m, ?_, rfl⟩
        rw [Set.mem_Iio]; by_contra hm
        have : Subsingleton ((PY.chainComplex R).X ((n : ℤ) - (m : ℤ))) :=
          PY.subsingleton_chainComplex_X_of_lt_zero R (by omega)
        exact hp (by simp [g, Module.finrank_zero_of_subsingleton])
    change Module.finrank R (((PX.boxProd PY).chainComplex R).X (n : ℤ)) = ∑ᶠ p : ℤ, g p
    rw [finsum_eq_sum_of_support_subset g hsupp,
      Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h),
      PathComplex.chainComplex_X_ofNat, finrank_invariantSubmodule_boxProd PX PY R n]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) := by omega
    change Module.finrank R (PX.invariantSubmodule R m) *
        Module.finrank R (PY.invariantSubmodule R (n - m)) = g (m : ℤ)
    dsimp only [g]; rw [hsub, PathComplex.chainComplex_X_ofNat, PathComplex.chainComplex_X_ofNat]

/-- Boundedness of $\partial$-invariant chains is preserved under box product over a field `R`. -/
theorem PathComplex.HasBoundedInvariant.boxProd {PX : PathComplex X} {PY : PathComplex Y}
    {R : Type w} [Field R] (hX : PX.HasBoundedInvariant R) (hY : PY.HasBoundedInvariant R) :
    (PX.boxProd PY).HasBoundedInvariant R := by
  obtain ⟨NX, hNX⟩ := (PX.hasBoundedInvariant_iff R).mp hX
  obtain ⟨NY, hNY⟩ := (PY.hasBoundedInvariant_iff R).mp hY
  rw [PathComplex.hasBoundedInvariant_iff]
  refine ⟨NX + NY, fun r hr ↦ ?_⟩
  have hsub : ∀ p : Fin (r + 1),
      Subsingleton (PX.invariantSubmodule R p.val ⊗[R] PY.invariantSubmodule R (r - p.val)) := by
    intro p
    by_cases hp : NX < p.val
    · have : Subsingleton (PX.invariantSubmodule R p.val) := hNX p.val hp
      exact ⟨fun a b ↦ by
        have hzero : ∀ z : PX.invariantSubmodule R p.val ⊗[R]
            PY.invariantSubmodule R (r - p.val), z = 0 := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul a₀ _ => simp [Subsingleton.elim a₀ 0]
          | add _ _ hx hy => simp [hx, hy]
        rw [hzero a, hzero b]⟩
    · have : Subsingleton (PY.invariantSubmodule R (r - p.val)) := hNY (r - p.val) (by omega)
      exact ⟨fun a b ↦ by
        have hzero : ∀ z : PX.invariantSubmodule R p.val ⊗[R]
            PY.invariantSubmodule R (r - p.val), z = 0 := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul _ b₀ => simp [Subsingleton.elim b₀ 0]
          | add _ _ hx hy => simp [hx, hy]
        rw [hzero a, hzero b]⟩
  have hpi : Subsingleton
      (∀ p : Fin (r + 1),
        PX.invariantSubmodule R p.val ⊗[R] PY.invariantSubmodule R (r - p.val)) :=
    Pi.instSubsingleton
  exact (boxProdKunnethEquiv PX PY R r).toEquiv.subsingleton

private theorem finrankSupport_subset_of_hasBoundedInvariant {V : Type*} (P : PathComplex V)
    (R : Type w) [Field R] {N : ℕ} (hN : ∀ p > N, Subsingleton (P.invariantSubmodule R p)) :
    GradedObject.finrankSupport (P.chainComplex R).X ⊆
      ((Finset.range (N + 1)).image (Int.ofNat : ℕ → ℤ) : Set ℤ) := by
  rw [GradedObject.finrankSupport_subset_iff]
  intro i hi
  cases i with
  | negSucc k =>
    have : Subsingleton ((P.chainComplex R).X (Int.negSucc k)) :=
      P.subsingleton_chainComplex_X_of_lt_zero R (Int.negSucc_lt_zero k)
    exact Module.finrank_zero_of_subsingleton
  | ofNat p =>
    have hp : p > N := by
      by_contra hle
      exact hi (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨p, Finset.mem_range.mpr (by omega), rfl⟩))
    have : Subsingleton ((P.chainComplex R).X (p : ℤ)) := hN p hp
    exact Module.finrank_zero_of_subsingleton

/-- Multiplicativity of Euler characteristic for GLMY chain complexes under box product over a
field `R` when `X` and `Y` are finite and both complexes have bounded invariant chains:
$\chi(C_\bullet(P_X \Box P_Y; R)) = \chi(C_\bullet(P_X; R)) \cdot \chi(C_\bullet(P_Y; R))$. -/
theorem PathComplex.eulerChar_boxProd (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [Field R] [Finite X] [Finite Y] (hX : PX.HasBoundedInvariant R)
    (hY : PY.HasBoundedInvariant R) :
    ((PX.boxProd PY).chainComplex R).eulerChar =
      (PX.chainComplex R).eulerChar * (PY.chainComplex R).eulerChar := by
  obtain ⟨NX, hNX⟩ := (PX.hasBoundedInvariant_iff R).mp hX
  obtain ⟨NY, hNY⟩ := (PY.hasBoundedInvariant_iff R).mp hY
  have hX_supp := finrankSupport_subset_of_hasBoundedInvariant PX R hNX
  have hY_supp := finrankSupport_subset_of_hasBoundedInvariant PY R hNY
  have hXY_supp : GradedObject.finrankSupport ((PX.boxProd PY).chainComplex R).X ⊆
      ((Finset.range (NX + NY + 1)).image (Int.ofNat : ℕ → ℤ) : Set ℤ) := by
    refine finrankSupport_subset_of_hasBoundedInvariant (PX.boxProd PY) R fun r hr ↦ ?_
    rw [← Module.finrank_zero_iff (R := R), finrank_invariantSubmodule_boxProd]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_le : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    by_cases hpg : NX < p
    · have : Subsingleton (PX.invariantSubmodule R p) := hNX p hpg
      simp [Module.finrank_zero_of_subsingleton]
    · have : Subsingleton (PY.invariantSubmodule R (r - p)) := hNY (r - p) (by omega)
      simp [Module.finrank_zero_of_subsingleton]
  rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ hXY_supp,
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ hX_supp,
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ hY_supp,
    Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h),
    Finset.sum_mul_sum]
  have hχ : ∀ m : ℕ, (((ComplexShape.down ℤ).χ (Int.ofNat m) : ℤˣ) : ℤ) = (-1 : ℤ) ^ m := by
    intro m
    change (((m : ℤ).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ) ^ m
    simp [Int.negOnePow_def]
  simp_rw [hχ, Int.ofNat_eq_natCast,
    fun p ↦ ((PX.boxProd PY).chainComplexXEquiv R p).finrank_eq,
    fun p ↦ (PX.chainComplexXEquiv R p).finrank_eq,
    fun p ↦ (PY.chainComplexXEquiv R p).finrank_eq]
  let FX : ℕ → ℤ := fun p ↦ (-1 : ℤ) ^ p * Module.finrank R (PX.invariantSubmodule R p)
  let FY : ℕ → ℤ := fun q ↦ (-1 : ℤ) ^ q * Module.finrank R (PY.invariantSubmodule R q)
  have hLHS : (∑ r ∈ Finset.range (NX + NY + 1),
      (-1 : ℤ) ^ r * (Module.finrank R ((PX.boxProd PY).invariantSubmodule R r) : ℤ)) =
      ∑ p ∈ Finset.range (NX + NY + 1), ∑ q ∈ Finset.range (NX + NY + 1 - p), FX p * FY q := by
    simp_rw [finrank_invariantSubmodule_boxProd, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
    have h1 : ∀ r ∈ Finset.range (NX + NY + 1), ∀ p ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ r * ((Module.finrank R (PX.invariantSubmodule R p) : ℤ) *
          (Module.finrank R (PY.invariantSubmodule R (r - p)) : ℤ)) = FX p * FY (r - p) := by
      intro r _ p hp
      have hpr : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      calc (-1 : ℤ) ^ r * ((Module.finrank R (PX.invariantSubmodule R p) : ℤ) *
              (Module.finrank R (PY.invariantSubmodule R (r - p)) : ℤ))
          = (-1 : ℤ) ^ (p + (r - p)) * ((Module.finrank R (PX.invariantSubmodule R p) : ℤ) *
              (Module.finrank R (PY.invariantSubmodule R (r - p)) : ℤ)) := by
            rw [Nat.add_sub_of_le hpr]
        _ = FX p * FY (r - p) := by dsimp only [FX, FY]; rw [pow_add]; ring
    rw [Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun p hp ↦ h1 r hr p hp,
      Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨r, p⟩ hrp; simp only [Finset.mem_sigma, Finset.mem_range] at hrp ⊢; omega
    · rintro ⟨r₁, p₁⟩ h₁ ⟨r₂, p₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
      obtain ⟨hp, hsub⟩ := Sigma.ext_iff.mp heq
      dsimp only at hp; subst hp
      have hsub' : r₁ - p₁ = r₂ - p₁ := eq_of_heq hsub
      have hr : r₁ = r₂ := by omega
      subst hr; rfl
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_sigma, Finset.mem_range] at hpq
      refine ⟨⟨p + q, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_range.mpr ?_⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
      all_goals dsimp only; omega
  have hFX : ∀ p > NX, FX p = 0 := fun p hp ↦ by
    have : Subsingleton (PX.invariantSubmodule R p) := hNX p hp
    simp [FX, Module.finrank_zero_of_subsingleton]
  have hFY : ∀ q > NY, FY q = 0 := fun q hq ↦ by
    have : Subsingleton (PY.invariantSubmodule R q) := hNY q hq
    simp [FY, Module.finrank_zero_of_subsingleton]
  rw [hLHS]
  calc (∑ p ∈ Finset.range (NX + NY + 1), ∑ q ∈ Finset.range (NX + NY + 1 - p), FX p * FY q)
      = ∑ p ∈ Finset.range (NX + 1), ∑ q ∈ Finset.range (NX + NY + 1 - p), FX p * FY q := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega : NX + 1 ≤ NX + NY + 1)) ?_
        intro p _ hp_not
        rw [hFX p (by rw [Finset.mem_range] at hp_not; omega)]
        simp only [zero_mul, Finset.sum_const_zero]
    _ = ∑ p ∈ Finset.range (NX + 1), ∑ q ∈ Finset.range (NY + 1), FX p * FY q := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_le : p ≤ NX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega : NY + 1 ≤ NX + NY + 1 - p)) ?_
        intro q _ hq_not
        rw [hFY q (by rw [Finset.mem_range] at hq_not; omega), mul_zero]

end RankAndEuler

end PathHomology
