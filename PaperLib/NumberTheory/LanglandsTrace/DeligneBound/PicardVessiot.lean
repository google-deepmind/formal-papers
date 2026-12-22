module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.PicardVessiotGalois
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Flat.Basic

/-!
# Picard–Vessiot Solution Spaces, Tannakian Splitting, and Semisimplicity Equivalence

This file establishes the Galois correspondence between differential submodules of a split
differential module `(M, ∇)` over `(L, D)` and Galois-invariant `K`-subspaces of its solution
space `V(M) = ker(∇_E)` over the Picard–Vessiot field `E = PVFrac D A`:
1. Extended connection `Dwork.pvExtNabla`, solution space `Dwork.pvSolSpace`, evaluation map
   `Dwork.pvSolEval` (injective by Wronskian), splitting predicate `Dwork.IsSplitByPV`, and the
   Galois action `Dwork.pvGalExt` / `Dwork.pvGalSolAct`.
2. Splitting closure under `DiffMod.ofMatrix`, direct sums (`isSplitByPV_prod`), tensor products
   (`isSplitByPV_tensorProduct`), duals (`isSplitByPV_dual`), and differential submodules
   (`isSplitByPV_diffSubmodule`).
3. Pivot-basis descent (`Dwork.pivot_basis_descent`), the order isomorphism
   `Dwork.diffSubmoduleOrderIso` between `DiffSubmodule dM` and Galois-invariant subspaces of
   `pvSolSpace D A dM`, `Dwork.diffSubmodule_iff_galoisInvariant`, and the main theorem
   `Dwork.isDiffSemisimple_iff_galoisSemisimple`.
-/

public section

open scoped TensorProduct Matrix

namespace Dwork

section AbstractSol

variable {K L E : Type*} [Field K] [Field L] [Algebra K L] [Field E] [Algebra L E] [Algebra K E]
  [IsScalarTower K L E]

private lemma exists_linear_retract {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) : ∃ φ : V →ₗ[F] F, φ v = 1 := by
  classical
  let b := Module.Basis.ofVectorSpace F V
  have hne : b.repr v ≠ 0 := fun h0 => hv (b.repr.injective (by rwa [map_zero]))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  exact ⟨(b.repr v i)⁻¹ • b.coord i, by simp [inv_mul_cancel₀ hi]⟩

/-- Minimal-support pivot generation lemma over a finite basis: if every support-minimal
nonzero vector in `U` normalized at one of its support coordinates satisfies `P`, then `U` is
spanned over `E` by `{w ∈ U | P w}`. -/
private lemma span_of_min_support {V ι : Type*} [AddCommGroup V] [Module E V]
    (b : Module.Basis ι E V) (U : Submodule E V) (P : V → Prop)
    (hP : ∀ u ∈ U, u ≠ 0 → ∀ j₀ ∈ (b.repr u).support,
      (∀ v ∈ U, v ≠ 0 → (b.repr v).support ⊂ (b.repr u).support → False) →
      P ((b.repr u j₀)⁻¹ • u)) :
    U ≤ Submodule.span E {w : V | w ∈ U ∧ P w} := by
  classical
  have hstep : ∀ (d : ℕ) (z : V), z ∈ U → (b.repr z).support.card ≤ d →
      z ∈ Submodule.span E {w : V | w ∈ U ∧ P w} := by
    intro d
    induction d with
    | zero =>
      intro z _ hcard
      have hsupp : (b.repr z).support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hz0 : z = 0 := b.repr.injective (by
        rw [map_zero]; exact Finsupp.support_eq_empty.mp hsupp)
      rw [hz0]; exact Submodule.zero_mem _
    | succ d ih =>
      intro z hz hcard
      by_cases hz0 : z = 0
      · rw [hz0]; exact Submodule.zero_mem _
      let Q : ℕ → Prop := fun k =>
        ∃ u ∈ U, u ≠ 0 ∧ (b.repr u).support ⊆ (b.repr z).support ∧ (b.repr u).support.card = k
      have hQ : ∃ k, Q k := ⟨(b.repr z).support.card, z, hz, hz0, Finset.Subset.refl _, rfl⟩
      obtain ⟨u, huU, hu0, hu_sub, hu_card⟩ := Nat.find_spec hQ
      have hmin : ∀ v ∈ U, v ≠ 0 → (b.repr v).support ⊂ (b.repr u).support → False :=
        fun v hvU hv0 hv_ssub => by
          have hle : Nat.find hQ ≤ (b.repr v).support.card :=
            Nat.find_min' hQ ⟨v, hvU, hv0, hv_ssub.subset.trans hu_sub, rfl⟩
          have hlt : (b.repr v).support.card < Nat.find hQ :=
            hu_card ▸ Finset.card_lt_card hv_ssub
          exact not_le_of_gt hlt hle
      have hsupp_ne : (b.repr u).support.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hempty
        exact hu0 (b.repr.injective (by rw [map_zero]; exact Finsupp.support_eq_empty.mp hempty))
      obtain ⟨j₀, hj₀⟩ := hsupp_ne
      have huj₀ : b.repr u j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀
      let u' : V := (b.repr u j₀)⁻¹ • u
      have hu'U : u' ∈ U := U.smul_mem _ huU
      have hu'P : P u' := hP u huU hu0 j₀ hj₀ hmin
      have hu'_j₀ : b.repr u' j₀ = 1 := by
        simp only [u', map_smul, smul_apply, smul_eq_mul, inv_mul_cancel₀ huj₀]
      have hu'_supp : (b.repr u').support = (b.repr u).support := by
        ext j
        rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
        simp only [u', map_smul, smul_apply, smul_eq_mul, mul_ne_zero_iff,
          and_iff_right (inv_ne_zero huj₀)]
      let z' : V := z - b.repr z j₀ • u'
      have hz'U : z' ∈ U := U.sub_mem hz (U.smul_mem _ hu'U)
      have hz'_ssub : (b.repr z').support ⊂ (b.repr z).support := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j₀, hu_sub hj₀, ?_⟩
          simp [z', hu'_j₀]
        · intro j hj
          rw [Finsupp.mem_support_iff] at hj
          by_contra hjnot
          have hzj : b.repr z j = 0 := Finsupp.notMem_support_iff.mp hjnot
          have huj : b.repr u' j = 0 := Finsupp.notMem_support_iff.mp
            (hu'_supp ▸ fun h => hjnot (hu_sub h))
          simp [z', hzj, huj] at hj
      have hz'_card : (b.repr z').support.card ≤ d :=
        Nat.le_of_lt_succ ((Finset.card_lt_card hz'_ssub).trans_le hcard)
      have hz'_span := ih z' hz'U hz'_card
      have hz_eq : z = z' + b.repr z j₀ • u' := by simp [z']
      rw [hz_eq]
      exact Submodule.add_mem _ hz'_span
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hu'U, hu'P⟩))
  intro z hz
  exact hstep (b.repr z).support.card z hz le_rfl

private noncomputable def extNablaAux (D : Derivation K L L) (DE : Derivation K E E)
    (hDE_alg : ∀ l : L, DE (algebraMap L E l) = algebraMap L E (D l))
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) :
    E ⊗[L] M →ₗ[K] E ⊗[L] M := by
  let f : E ⊗[L] M →+ E ⊗[L] M := TensorProduct.liftAddHom
    { toFun := fun e =>
        { toFun := fun m => DE e ⊗ₜ[L] m + e ⊗ₜ[L] dM.nabla m
          map_zero' := by simp
          map_add' := fun x y => by simp only [map_add, TensorProduct.tmul_add]; abel }
      map_zero' := by ext m; simp
      map_add' := fun x y => by
        ext m
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, map_add,
          TensorProduct.add_tmul]
        abel }
    (fun l e m => by
      change DE (l • e) ⊗ₜ[L] m + (l • e) ⊗ₜ[L] dM.nabla m =
        DE e ⊗ₜ[L] (l • m) + e ⊗ₜ[L] dM.nabla (l • m)
      rw [Algebra.smul_def l e, DE.leibniz, hDE_alg l, dM.leibniz l m, smul_eq_mul, smul_eq_mul]
      have h1 : (algebraMap L E l * DE e + e * algebraMap L E (D l)) ⊗ₜ[L] m =
          (l • DE e) ⊗ₜ[L] m + (D l • e) ⊗ₜ[L] m := by
        rw [TensorProduct.add_tmul, Algebra.smul_def, Algebra.smul_def, mul_comm e]
      have h2 : (l • DE e) ⊗ₜ[L] m = DE e ⊗ₜ[L] (l • m) := TensorProduct.smul_tmul _ _ _
      have h3 : (D l • e) ⊗ₜ[L] m = e ⊗ₜ[L] (D l • m) := TensorProduct.smul_tmul _ _ _
      have h4 : (algebraMap L E l * e) ⊗ₜ[L] dM.nabla m = e ⊗ₜ[L] (l • dM.nabla m) := by
        rw [← Algebra.smul_def, TensorProduct.smul_tmul]
      rw [h1, h2, h3, h4, TensorProduct.tmul_add]; abel)
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c z => by
        induction z using TensorProduct.inductionOn with
        | tmul e m =>
          change f (c • (e ⊗ₜ[L] m)) = c • f (e ⊗ₜ[L] m)
          rw [TensorProduct.smul_tmul']
          change DE (c • e) ⊗ₜ[L] m + (c • e) ⊗ₜ[L] dM.nabla m =
            c • (DE e ⊗ₜ[L] m + e ⊗ₜ[L] dM.nabla m)
          rw [DE.map_smul, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }

private lemma extNablaAux_tmul (D : Derivation K L L) (DE : Derivation K E E)
    (hDE_alg : ∀ l : L, DE (algebraMap L E l) = algebraMap L E (D l))
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) (e : E) (m : M) :
    extNablaAux D DE hDE_alg dM (e ⊗ₜ[L] m) = DE e ⊗ₜ[L] m + e ⊗ₜ[L] dM.nabla m := rfl

private lemma extNablaAux_smul (D : Derivation K L L) (DE : Derivation K E E)
    (hDE_alg : ∀ l : L, DE (algebraMap L E l) = algebraMap L E (D l))
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) (f : E) (z : E ⊗[L] M) :
    extNablaAux D DE hDE_alg dM (f • z) = DE f • z + f • extNablaAux D DE hDE_alg dM z := by
  induction z using TensorProduct.inductionOn with
  | tmul e m =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, extNablaAux_tmul, DE.leibniz,
      TensorProduct.add_tmul, smul_add]
    rw [mul_comm e (DE f)]; abel
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel

private noncomputable def solEvalAux (D : Derivation K L L) (DE : Derivation K E E)
    (hDE_alg : ∀ l : L, DE (algebraMap L E l) = algebraMap L E (D l))
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) :
    E ⊗[K] LinearMap.ker (extNablaAux D DE hDE_alg dM) →ₗ[E] E ⊗[L] M :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.mk₂' E K (fun f (v : LinearMap.ker (extNablaAux D DE hDE_alg dM)) => f • v.val)
      (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => mul_smul _ _ _)
      (fun _ _ _ => smul_add _ _ _) (fun c f v => by
        change f • (c • v.val) = c • (f • v.val)
        exact smul_comm f c v.val))

private lemma solEvalAux_tmul (D : Derivation K L L) (DE : Derivation K E E)
    (hDE_alg : ∀ l : L, DE (algebraMap L E l) = algebraMap L E (D l))
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (f : E) (v : LinearMap.ker (extNablaAux D DE hDE_alg dM)) :
    solEvalAux D DE hDE_alg dM (f ⊗ₜ[K] v) = f • v.val := rfl

private lemma solEvalAux_injective (D : Derivation K L L) (DE : Derivation K E E)
    (hDE_alg : ∀ l : L, DE (algebraMap L E l) = algebraMap L E (D l))
    (hconstE : ∀ f : E, DE f = 0 → f ∈ Set.range (algebraMap K E))
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) :
    Function.Injective (solEvalAux D DE hDE_alg dM) := by
  classical
  let V := LinearMap.ker (extNablaAux D DE hDE_alg dM)
  let b := Module.Basis.ofVectorSpace K V
  let bE : Module.Basis (Module.Basis.ofVectorSpaceIndex K V) E (E ⊗[K] V) := b.baseChange E
  have hindep_K : LinearIndependent K (fun i => (b i).val) :=
    b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hsimple : IsSimpleDiffRing DE := ⟨inferInstance, fun I _ => Ideal.eq_bot_or_top I⟩
  have hindep_E : LinearIndependent E (fun i => (b i).val) :=
    wronskian_linearIndep DE hsimple hconstE (extNablaAux D DE hDE_alg dM).toAddMonoidHom
      (extNablaAux_smul D DE hDE_alg dM) (fun i => (b i).property) hindep_K
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro t ht
  rw [LinearMap.mem_ker] at ht; rw [Submodule.mem_bot]
  have hrepr : t = ∑ i ∈ (bE.repr t).support, bE.repr t i • bE i := by
    conv_lhs => rw [← bE.linearCombination_repr t]
    rfl
  have hsum : ∑ i ∈ (bE.repr t).support, bE.repr t i • (b i).val = 0 := by
    have h0 := ht
    rw [hrepr, map_sum] at h0
    refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans h0
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      solEvalAux_tmul]
  rw [hrepr]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [(linearIndependent_iff'.mp hindep_E) (bE.repr t).support (fun i => bE.repr t i) hsum j hj,
    zero_smul]

private lemma isSplit_dual_aux (D : Derivation K L L) (DE : Derivation K E E)
    (hDE_alg : ∀ l : L, DE (algebraMap L E l) = algebraMap L E (D l))
    (hconstE : ∀ f : E, DE f = 0 → f ∈ Set.range (algebraMap K E))
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : Function.Surjective (solEvalAux D DE hDE_alg dM)) :
    Function.Surjective (solEvalAux D DE hDE_alg dM.dual) := by
  classical
  let V := LinearMap.ker (extNablaAux D DE hDE_alg dM)
  let b := Module.Basis.ofVectorSpace L M
  have : Finite (Module.Basis.ofVectorSpaceIndex L M) := Module.Finite.finite_basis b
  let : Fintype (Module.Basis.ofVectorSpaceIndex L M) := Fintype.ofFinite _
  let bE := b.baseChange E
  let bDualE := b.dualBasis.baseChange E
  let ev : (E ⊗[L] Module.Dual L M) →ₗ[E] (E ⊗[L] M) →ₗ[E] E :=
    TensorProduct.AlgebraTensorModule.lift
      (LinearMap.mk₂' E L (fun f₁ (φ : Module.Dual L M) =>
        TensorProduct.AlgebraTensorModule.lift
          (LinearMap.mk₂' E L (fun f₂ (m : M) => f₁ * f₂ * algebraMap L E (φ m))
            (fun _ _ _ => by ring) (fun _ _ _ => by simp only [smul_eq_mul]; ring)
            (fun _ _ _ => by rw [map_add, map_add, mul_add])
            (fun l f₂ m => by
              simp only [map_smul, smul_eq_mul, Algebra.smul_def, map_mul]; ring)))
        (fun f₁ f₂ φ => by
          apply TensorProduct.AlgebraTensorModule.ext; intro f m
          change (f₁ + f₂) * f * algebraMap L E (φ m) =
            f₁ * f * algebraMap L E (φ m) + f₂ * f * algebraMap L E (φ m); ring)
        (fun c f₁ φ => by
          apply TensorProduct.AlgebraTensorModule.ext; intro f m
          change (c * f₁) * f * algebraMap L E (φ m) = c * (f₁ * f * algebraMap L E (φ m)); ring)
        (fun f₁ φ₁ φ₂ => by
          apply TensorProduct.AlgebraTensorModule.ext; intro f m
          change f₁ * f * algebraMap L E (φ₁ m + φ₂ m) =
            f₁ * f * algebraMap L E (φ₁ m) + f₁ * f * algebraMap L E (φ₂ m)
          rw [map_add, mul_add])
        (fun l f₁ φ => by
          apply TensorProduct.AlgebraTensorModule.ext; intro f m
          change f₁ * f * algebraMap L E (l * φ m) = l • (f₁ * f * algebraMap L E (φ m))
          rw [Algebra.smul_def, map_mul]; ring))
  have hev_tmul : ∀ (f₁ f₂ : E) (φ : Module.Dual L M) (m : M),
      ev (f₁ ⊗ₜ[L] φ) (f₂ ⊗ₜ[L] m) = f₁ * f₂ * algebraMap L E (φ m) := fun _ _ _ _ => rfl
  have hev_deriv : ∀ (u : E ⊗[L] Module.Dual L M) (z : E ⊗[L] M),
      DE (ev u z) = ev (extNablaAux D DE hDE_alg dM.dual u) z +
        ev u (extNablaAux D DE hDE_alg dM z) := fun u z => by
    induction u using TensorProduct.inductionOn with
    | tmul f₁ φ =>
      induction z using TensorProduct.inductionOn with
      | tmul f₂ m =>
        simp only [hev_tmul, extNablaAux_tmul, map_add, LinearMap.add_apply,
          DiffMod.dual_nabla_apply, map_sub, DE.leibniz, hDE_alg, smul_eq_mul]
        ring
      | add x y hx hy => simp only [map_add, hx, hy]; ring
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; ring
  have hpair_ev : ∀ i j, ev (bDualE i) (bE j) = if i = j then (1 : E) else 0 := fun i j => by
    rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, hev_tmul, one_mul, one_mul,
      Module.Basis.dualBasis_apply_self]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hev_zero : ∀ u : E ⊗[L] Module.Dual L M, (∀ z : E ⊗[L] M, ev u z = 0) → u = 0 := by
    intro u hu
    rw [← bDualE.sum_repr u]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := hu (bE i)
    rw [← bDualE.sum_repr u, map_sum, LinearMap.sum_apply] at hi
    have hterm : ∀ j, ev (bDualE.repr u j • bDualE j) (bE i) =
        if j = i then bDualE.repr u j else 0 := fun j => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hpair_ev]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_eq_single i
      (fun j _ hji => by simp [hji]) (fun h => absurd (Finset.mem_univ i) h)] at hi
    simp only [↓reduceIte] at hi
    rw [hi, zero_smul]
  let eEval : E ⊗[K] V ≃ₗ[E] E ⊗[L] M :=
    LinearEquiv.ofBijective (solEvalAux D DE hDE_alg dM)
      ⟨solEvalAux_injective D DE hDE_alg hconstE dM, hsplit⟩
  have : Module.Finite E (E ⊗[L] M) := Module.Finite.of_basis bE
  have hfinE : Module.Finite E (E ⊗[K] V) := Module.Finite.equiv eEval.symm
  let bV := Module.Basis.ofVectorSpace K V
  have : Finite (Module.Basis.ofVectorSpaceIndex K V) :=
    Module.Finite.finite_basis (bV.baseChange E)
  let : Fintype (Module.Basis.ofVectorSpaceIndex K V) := Fintype.ofFinite _
  let bVE := bV.baseChange E
  have hbVE_coord : ∀ (k : Module.Basis.ofVectorSpaceIndex K V) (f : E) (v : V),
      bVE.coord k (f ⊗ₜ[K] v) = f * algebraMap K E (bV.repr v k) := fun k f v => by
    rw [Module.Basis.coord_apply]
    conv_lhs => rw [← bV.sum_repr v, TensorProduct.tmul_sum, map_sum]
    change (FunLike.evalAddMonoidHom _ k) (∑ j, bVE.repr (f ⊗ₜ[K] (bV.repr v j • bV j))) = _
    rw [map_sum]
    change ∑ j, bVE.repr (f ⊗ₜ[K] (bV.repr v j • bV j)) k = _
    have hterm : ∀ j, bVE.repr (f ⊗ₜ[K] (bV.repr v j • bV j)) k =
        if j = k then f * algebraMap K E (bV.repr v j) else 0 := fun j => by
      have : f ⊗ₜ[K] (bV.repr v j • bV j) = (f * algebraMap K E (bV.repr v j)) • bVE j := by
        rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          mul_comm f, ← Algebra.smul_def, TensorProduct.smul_tmul]
      rw [this, map_smul, bVE.repr_self, smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases h : j = k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_eq_single k
      (fun j _ hjk => by simp [hjk]) (fun h => absurd (Finset.mem_univ k) h)]
    simp
  have hev_dual : ∀ (ψ : E ⊗[L] M →ₗ[E] E) (w : E ⊗[L] M),
      ev (∑ i, ψ (bE i) • bDualE i) w = ψ w := fun ψ w => by
    conv_rhs => rw [← bE.sum_repr w]
    conv_lhs => rw [← bE.sum_repr w]
    rw [map_sum (ev (∑ i, ψ (bE i) • bDualE i)), map_sum ψ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    congr 1
    rw [map_sum, LinearMap.sum_apply]
    have hterm : ∀ i, (ev (ψ (bE i) • bDualE i)) (bE j) =
        if i = j then ψ (bE i) else 0 := fun i => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hpair_ev]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_eq_single j
      (fun i _ hij => by simp [hij]) (fun h => absurd (Finset.mem_univ j) h)]
    simp
  let dualSol : Module.Basis.ofVectorSpaceIndex K V →
      LinearMap.ker (extNablaAux D DE hDE_alg dM.dual) := fun k =>
    let ψ : E ⊗[L] M →ₗ[E] E := (bVE.coord k).comp eEval.symm.toLinearMap
    let u : E ⊗[L] Module.Dual L M := ∑ i, ψ (bE i) • bDualE i
    ⟨u, by
      rw [LinearMap.mem_ker]
      apply hev_zero
      intro z
      obtain ⟨t, rfl⟩ := hsplit z
      induction t using TensorProduct.inductionOn with
      | tmul f v =>
        rw [solEvalAux_tmul, map_smul, smul_eq_mul]
        have hv1 : eEval.symm v.val = (1 : E) ⊗ₜ[K] v :=
          eEval.injective (by
            rw [LinearEquiv.apply_symm_apply]
            change v.val = solEvalAux D DE hDE_alg dM ((1 : E) ⊗ₜ[K] v)
            rw [solEvalAux_tmul, one_smul])
        have hψv : ev u v.val = algebraMap K E (bV.repr v k) := by
          rw [hev_dual]
          change bVE.coord k (eEval.symm v.val) = _
          rw [hv1, hbVE_coord, one_mul]
        have h0 := hev_deriv u v.val
        rw [hψv, DE.map_algebraMap, v.property, map_zero, add_zero] at h0
        rw [← h0, mul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]⟩
  intro u
  refine ⟨∑ k, ev u (bV k).val ⊗ₜ[K] dualSol k, ?_⟩
  rw [← sub_eq_zero]
  apply hev_zero
  intro z
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  obtain ⟨t, rfl⟩ := hsplit z
  rw [map_sum, map_sum, LinearMap.sum_apply]
  have hterm : ∀ k, ev (solEvalAux D DE hDE_alg dM.dual (ev u (bV k).val ⊗ₜ[K] dualSol k))
      (solEvalAux D DE hDE_alg dM t) =
      ev u (bV k).val * bVE.coord k (eEval.symm (solEvalAux D DE hDE_alg dM t)) := fun k => by
    rw [solEvalAux_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    exact hev_dual ((bVE.coord k).comp eEval.symm.toLinearMap) _
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  clear hterm
  induction t using TensorProduct.inductionOn with
  | tmul f v =>
    rw [solEvalAux_tmul]
    have hfv : eEval.symm (f • v.val) = f ⊗ₜ[K] v :=
      eEval.injective (by
        rw [LinearEquiv.apply_symm_apply]
        change f • v.val = solEvalAux D DE hDE_alg dM (f ⊗ₜ[K] v)
        rw [solEvalAux_tmul])
    rw [hfv, map_smul, smul_eq_mul]
    conv_rhs => rw [← bV.sum_repr v, Submodule.coe_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbVE_coord, Submodule.coe_smul_of_tower, ← algebraMap_smul E (bV.repr v k) (bV k).val,
      map_smul, smul_eq_mul]
    ring
  | add x y hx hy =>
    rw [(solEvalAux D DE hDE_alg dM).map_add, map_add, map_add]
    simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]

private lemma isSplit_tensorProduct_aux (D : Derivation K L L) (DE : Derivation K E E)
    (hDE_alg : ∀ l : L, DE (algebraMap L E l) = algebraMap L E (D l))
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    {dM₁ : DiffMod K L D M₁} {dM₂ : DiffMod K L D M₂}
    (h₁ : Function.Surjective (solEvalAux D DE hDE_alg dM₁))
    (h₂ : Function.Surjective (solEvalAux D DE hDE_alg dM₂)) :
    Function.Surjective (solEvalAux D DE hDE_alg (dM₁.tensorProduct dM₂)) := by
  let prodMap : (E ⊗[L] M₁) →ₗ[E] (E ⊗[L] M₂) →ₗ[E] E ⊗[L] (M₁ ⊗[L] M₂) :=
    TensorProduct.AlgebraTensorModule.lift
      (LinearMap.mk₂' E L (fun f₁ (m₁ : M₁) =>
        TensorProduct.AlgebraTensorModule.lift
          (LinearMap.mk₂' E L (fun f₂ (m₂ : M₂) => (f₁ * f₂) ⊗ₜ[L] (m₁ ⊗ₜ[L] m₂))
            (fun _ _ _ => by rw [mul_add, TensorProduct.add_tmul])
            (fun c f₂ m₂ => by
              rw [TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
              congr 1; ring)
            (fun _ _ _ => by rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
            (fun l f₂ m₂ => by
              rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
                Algebra.smul_def])))
        (fun f₁ f₂ m₁ => by
          apply TensorProduct.AlgebraTensorModule.ext; intro f m
          change ((f₁ + f₂) * f) ⊗ₜ[L] (m₁ ⊗ₜ[L] m) =
            (f₁ * f) ⊗ₜ[L] (m₁ ⊗ₜ[L] m) + (f₂ * f) ⊗ₜ[L] (m₁ ⊗ₜ[L] m)
          rw [add_mul, TensorProduct.add_tmul])
        (fun c f₁ m₁ => by
          apply TensorProduct.AlgebraTensorModule.ext; intro f m
          change ((c * f₁) * f) ⊗ₜ[L] (m₁ ⊗ₜ[L] m) = c • ((f₁ * f) ⊗ₜ[L] (m₁ ⊗ₜ[L] m))
          rw [mul_assoc, TensorProduct.smul_tmul', smul_eq_mul])
        (fun f₁ m₁ m₁' => by
          apply TensorProduct.AlgebraTensorModule.ext; intro f m
          change (f₁ * f) ⊗ₜ[L] ((m₁ + m₁') ⊗ₜ[L] m) =
            (f₁ * f) ⊗ₜ[L] (m₁ ⊗ₜ[L] m) + (f₁ * f) ⊗ₜ[L] (m₁' ⊗ₜ[L] m)
          rw [TensorProduct.add_tmul, TensorProduct.tmul_add])
        (fun l f₁ m₁ => by
          apply TensorProduct.AlgebraTensorModule.ext; intro f m
          change (f₁ * f) ⊗ₜ[L] ((l • m₁) ⊗ₜ[L] m) = l • ((f₁ * f) ⊗ₜ[L] (m₁ ⊗ₜ[L] m))
          rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']))
  have hprod_tmul : ∀ (f₁ f₂ : E) (m₁ : M₁) (m₂ : M₂),
      prodMap (f₁ ⊗ₜ[L] m₁) (f₂ ⊗ₜ[L] m₂) = (f₁ * f₂) ⊗ₜ[L] (m₁ ⊗ₜ[L] m₂) := fun _ _ _ _ => rfl
  have hprod_nabla : ∀ (z₁ : E ⊗[L] M₁) (z₂ : E ⊗[L] M₂),
      extNablaAux D DE hDE_alg (dM₁.tensorProduct dM₂) (prodMap z₁ z₂) =
        prodMap (extNablaAux D DE hDE_alg dM₁ z₁) z₂ +
          prodMap z₁ (extNablaAux D DE hDE_alg dM₂ z₂) := fun z₁ z₂ => by
    induction z₁ using TensorProduct.inductionOn with
    | tmul f₁ m₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul f₂ m₂ =>
        rw [hprod_tmul, extNablaAux_tmul, extNablaAux_tmul, extNablaAux_tmul,
          DiffMod.tensorProduct_nabla_tmul, DE.leibniz, smul_eq_mul, smul_eq_mul,
          map_add, LinearMap.add_apply, map_add, hprod_tmul, hprod_tmul, hprod_tmul, hprod_tmul,
          TensorProduct.add_tmul, TensorProduct.tmul_add, mul_comm f₂ (DE f₁)]
        abel
      | add x y hx hy => simp only [map_add, hx, hy]; abel
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; abel
  have hprod_sol : ∀ (v₁ : LinearMap.ker (extNablaAux D DE hDE_alg dM₁))
      (v₂ : LinearMap.ker (extNablaAux D DE hDE_alg dM₂)),
      prodMap v₁.val v₂.val ∈ LinearMap.ker (extNablaAux D DE hDE_alg (dM₁.tensorProduct dM₂)) :=
    fun v₁ v₂ => by
      rw [LinearMap.mem_ker, hprod_nabla, v₁.property, v₂.property, map_zero,
          LinearMap.zero_apply, map_zero,
        add_zero]
  have hprod_range : ∀ (t₁ : E ⊗[K] LinearMap.ker (extNablaAux D DE hDE_alg dM₁))
      (t₂ : E ⊗[K] LinearMap.ker (extNablaAux D DE hDE_alg dM₂)),
      prodMap (solEvalAux D DE hDE_alg dM₁ t₁) (solEvalAux D DE hDE_alg dM₂ t₂) ∈
        (solEvalAux D DE hDE_alg (dM₁.tensorProduct dM₂)).range := fun t₁ t₂ => by
    induction t₁ using TensorProduct.inductionOn with
    | tmul f₁ v₁ =>
      induction t₂ using TensorProduct.inductionOn with
      | tmul f₂ v₂ =>
        refine ⟨(f₁ * f₂) ⊗ₜ[K] ⟨prodMap v₁.val v₂.val, hprod_sol v₁ v₂⟩, ?_⟩
        rw [solEvalAux_tmul, solEvalAux_tmul, solEvalAux_tmul, map_smul, map_smul,
          LinearMap.smul_apply, ← mul_smul, mul_comm f₂ f₁]
      | add x y hx hy => simp only [map_add]; exact add_mem hx hy
    | add x y hx hy => simp only [map_add, LinearMap.add_apply]; exact add_mem hx hy
  intro z
  change z ∈ (solEvalAux D DE hDE_alg (dM₁.tensorProduct dM₂)).range
  induction z using TensorProduct.inductionOn with
  | tmul f m =>
    induction m using TensorProduct.inductionOn with
    | tmul m₁ m₂ =>
      obtain ⟨t₁, ht₁⟩ := h₁ (f ⊗ₜ[L] m₁)
      obtain ⟨t₂, ht₂⟩ := h₂ ((1 : E) ⊗ₜ[L] m₂)
      have heq : f ⊗ₜ[L] (m₁ ⊗ₜ[L] m₂) =
          prodMap (solEvalAux D DE hDE_alg dM₁ t₁) (solEvalAux D DE hDE_alg dM₂ t₂) := by
        rw [ht₁, ht₂, hprod_tmul, mul_one]
      rw [heq]; exact hprod_range t₁ t₂
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
  | add x y hx hy => exact add_mem hx hy

private lemma span_sol_eq_aux (D : Derivation K L L) (DE : Derivation K E E)
    (hDE_alg : ∀ l : L, DE (algebraMap L E l) = algebraMap L E (D l))
    (hconstE : ∀ f : E, DE f = 0 → f ∈ Set.range (algebraMap K E))
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : Function.Surjective (solEvalAux D DE hDE_alg dM))
    (U : Submodule E (E ⊗[L] M)) (hU_nabla : ∀ z ∈ U, extNablaAux D DE hDE_alg dM z ∈ U) :
    Submodule.span E {z : E ⊗[L] M | z ∈ U ∧ z ∈ LinearMap.ker (extNablaAux D DE hDE_alg dM)} =
      U := by
  classical
  let V := LinearMap.ker (extNablaAux D DE hDE_alg dM)
  let eEval : E ⊗[K] V ≃ₗ[E] E ⊗[L] M :=
    LinearEquiv.ofBijective (solEvalAux D DE hDE_alg dM)
      ⟨solEvalAux_injective D DE hDE_alg hconstE dM, hsplit⟩
  let bM := Module.Basis.ofVectorSpace L M
  have : Finite (Module.Basis.ofVectorSpaceIndex L M) := Module.Finite.finite_basis bM
  have : Module.Finite E (E ⊗[L] M) := Module.Finite.of_basis (bM.baseChange E)
  have : Module.Finite E (E ⊗[K] V) := Module.Finite.equiv eEval.symm
  let bV := Module.Basis.ofVectorSpace K V
  have : Finite (Module.Basis.ofVectorSpaceIndex K V) :=
    Module.Finite.finite_basis (bV.baseChange E)
  let : Fintype (Module.Basis.ofVectorSpaceIndex K V) := Fintype.ofFinite _
  let ι := Module.Basis.ofVectorSpaceIndex K V
  let bEM : Module.Basis ι E (E ⊗[L] M) := (bV.baseChange E).map eEval
  have hbEM_apply : ∀ i : ι, bEM i = (bV i).val := fun i => by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    change solEvalAux D DE hDE_alg dM ((1 : E) ⊗ₜ[K] bV i) = (bV i).val
    rw [solEvalAux_tmul, one_smul]
  have hbEM_repr_nabla : ∀ (z : E ⊗[L] M) (j : ι),
      bEM.repr (extNablaAux D DE hDE_alg dM z) j = DE (bEM.repr z j) := fun z j => by
    have hnab : extNablaAux D DE hDE_alg dM z = ∑ i : ι, DE (bEM.repr z i) • bEM i := by
      conv_lhs => rw [← bEM.sum_repr z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [extNablaAux_smul, hbEM_apply, (bV i).property, smul_zero, add_zero]
    rw [hnab, map_sum]
    change (FunLike.evalAddMonoidHom _ j) (∑ i : ι, bEM.repr (DE (bEM.repr z i) • bEM i)) = _
    rw [map_sum]
    change ∑ i : ι, bEM.repr (DE (bEM.repr z i) • bEM i) j = _
    have hterm : ∀ i : ι, bEM.repr (DE (bEM.repr z i) • bEM i) j =
        if i = j then DE (bEM.repr z i) else 0 := fun i => by
      rw [map_smul, bEM.repr_self, smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_eq_single j
      (fun i _ hij => by simp [hij]) (fun h => absurd (Finset.mem_univ j) h)]
    simp
  refine le_antisymm (Submodule.span_le.mpr fun _ h => h.1) ?_
  exact span_of_min_support bEM U (fun w => w ∈ V) fun u huU hu0 j₀ hj₀ hmin => by
    have huj₀ : bEM.repr u j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀
    let u' : E ⊗[L] M := (bEM.repr u j₀)⁻¹ • u
    have hu'U : u' ∈ U := U.smul_mem _ huU
    have hu'_j₀ : bEM.repr u' j₀ = 1 := by
      simp only [u', map_smul, smul_apply, smul_eq_mul, inv_mul_cancel₀ huj₀]
    have hu'_supp : (bEM.repr u').support = (bEM.repr u).support := by
      ext j
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      simp only [u', map_smul, smul_apply, smul_eq_mul, mul_ne_zero_iff,
        and_iff_right (inv_ne_zero huj₀)]
    change extNablaAux D DE hDE_alg dM u' = 0
    by_contra hdu0
    refine hmin (extNablaAux D DE hDE_alg dM u') (hU_nabla u' hu'U) hdu0 ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j₀, hj₀, by simp [hbEM_repr_nabla, hu'_j₀]⟩
    · intro j hj
      rw [Finsupp.mem_support_iff, hbEM_repr_nabla] at hj
      by_contra hjnot
      have h0 : bEM.repr u' j = 0 := Finsupp.notMem_support_iff.mp (hu'_supp ▸ hjnot)
      rw [h0, map_zero] at hj
      exact hj rfl

end AbstractSol

section SolutionSpaces

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Extended connection `∇_E : E ⊗[L] M →ₗ[K] E ⊗[L] M` over `E = PVFrac D A`,
`∇_E(f ⊗ m) = D_E(f) ⊗ m + f ⊗ ∇(m)`. -/
noncomputable def pvExtNabla [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) :
    PVFrac D A ⊗[L] M →ₗ[K] PVFrac D A ⊗[L] M :=
  extNablaAux D (pvFracDeriv D A) (pvFracDeriv_algebraMap_field D A) dM

@[simp]
lemma pvExtNabla_tmul [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (e : PVFrac D A) (m : M) :
    pvExtNabla D A dM (e ⊗ₜ[L] m) = pvFracDeriv D A e ⊗ₜ[L] m + e ⊗ₜ[L] dM.nabla m := by rfl

lemma pvExtNabla_smul [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (f : PVFrac D A) (z : PVFrac D A ⊗[L] M) :
    pvExtNabla D A dM (f • z) = pvFracDeriv D A f • z + f • pvExtNabla D A dM z :=
  extNablaAux_smul D (pvFracDeriv D A) (pvFracDeriv_algebraMap_field D A) dM f z

/-- The `K`-vector space of horizontal sections (solutions) `V(M) = ker(∇_E)` in `E ⊗[L] M`. -/
noncomputable def pvSolSpace [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) : Submodule K (PVFrac D A ⊗[L] M) :=
  LinearMap.ker (pvExtNabla D A dM)

@[simp]
lemma mem_pvSolSpace [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) {z : PVFrac D A ⊗[L] M} :
    z ∈ pvSolSpace D A dM ↔ pvExtNabla D A dM z = 0 := by rfl

/-- Canonical `E`-linear evaluation map `E ⊗[K] V(M) →ₗ[E] E ⊗[L] M`, `f ⊗ v ↦ f • v`. -/
noncomputable def pvSolEval [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) :
    PVFrac D A ⊗[K] pvSolSpace D A dM →ₗ[PVFrac D A] PVFrac D A ⊗[L] M :=
  solEvalAux D (pvFracDeriv D A) (pvFracDeriv_algebraMap_field D A) dM

@[simp]
lemma pvSolEval_tmul [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (f : PVFrac D A) (v : pvSolSpace D A dM) :
    pvSolEval D A dM (f ⊗ₜ[K] v) = f • v.val := by rfl

lemma pvSolEval_injective [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) :
    Function.Injective (pvSolEval D A dM) :=
  solEvalAux_injective D (pvFracDeriv D A) (pvFracDeriv_algebraMap_field D A)
    (fun _ hr => const_eq_K_pvFrac D hconst A hr) dM

/-- A differential module `(M, ∇)` is *split by `PVFrac D A`* when `E ⊗[K] V(M) → E ⊗[L] M` is
surjective (hence an `E`-linear isomorphism by `pvSolEval_injective`). -/
def IsSplitByPV [CharZero K] {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) : Prop :=
  Function.Surjective (pvSolEval D A dM)

/-- Induced `E`-linear isomorphism `E ⊗[K] V(M) ≃ₗ[E] E ⊗[L] M` for a split differential module. -/
noncomputable def pvSolEvalEquiv [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (hsplit : IsSplitByPV D A dM) :
    PVFrac D A ⊗[K] pvSolSpace D A dM ≃ₗ[PVFrac D A] PVFrac D A ⊗[L] M :=
  LinearEquiv.ofBijective (pvSolEval D A dM) ⟨pvSolEval_injective D hconst A dM, hsplit⟩

/-- Semilinear Galois action `σ ⊗ id` on `E ⊗[L] M`. -/
noncomputable def pvGalExt [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (σ : PVGal D A) : PVFrac D A ⊗[L] M →ₗ[L] PVFrac D A ⊗[L] M :=
  LinearMap.rTensor M (pvGalFrac D A σ).toLinearMap

@[simp]
lemma pvGalExt_tmul [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (σ : PVGal D A) (f : PVFrac D A) (m : M) :
    pvGalExt D A σ (f ⊗ₜ[L] m) = pvGalFrac D A σ f ⊗ₜ[L] m :=
  LinearMap.rTensor_tmul _ _ _ _

lemma pvGalExt_smul [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (σ : PVGal D A) (f : PVFrac D A) (z : PVFrac D A ⊗[L] M) :
    pvGalExt D A σ (f • z) = pvGalFrac D A σ f • pvGalExt D A σ z := by
  induction z using TensorProduct.inductionOn with
  | tmul e m =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, pvGalExt_tmul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

lemma pvGalExt_comm_nabla [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (σ : PVGal D A) (z : PVFrac D A ⊗[L] M) :
    pvExtNabla D A dM (pvGalExt D A σ z) = pvGalExt D A σ (pvExtNabla D A dM z) := by
  induction z using TensorProduct.inductionOn with
  | tmul f m =>
    simp only [pvGalExt_tmul, pvExtNabla_tmul, map_add, pvGalFrac_comm_deriv]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Galois representation of `PVGal D A` as `K`-linear automorphisms of `pvSolSpace D A dM`. -/
noncomputable def pvGalSolAct [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (σ : PVGal D A) :
    pvSolSpace D A dM ≃ₗ[K] pvSolSpace D A dM :=
  { toFun := fun v => ⟨pvGalExt D A σ v.val, by
      rw [mem_pvSolSpace, pvGalExt_comm_nabla, v.property, map_zero]⟩
    invFun := fun v => ⟨pvGalExt D A σ⁻¹ v.val, by
      rw [mem_pvSolSpace, pvGalExt_comm_nabla, v.property, map_zero]⟩
    left_inv := fun v => by
      rcases v with ⟨z, hz⟩
      apply Subtype.ext
      change pvGalExt D A σ⁻¹ (pvGalExt D A σ z) = z
      clear hz
      induction z using TensorProduct.inductionOn with
      | tmul f m =>
        simp only [pvGalExt_tmul, ← pvGalFrac_mul, inv_mul_cancel, pvGalFrac_one]
      | add x y hx hy =>
        rw [(pvGalExt D A σ).map_add, (pvGalExt D A σ⁻¹).map_add, hx, hy]
    right_inv := fun v => by
      rcases v with ⟨z, hz⟩
      apply Subtype.ext
      change pvGalExt D A σ (pvGalExt D A σ⁻¹ z) = z
      clear hz
      induction z using TensorProduct.inductionOn with
      | tmul f m =>
        simp only [pvGalExt_tmul, ← pvGalFrac_mul, mul_inv_cancel, pvGalFrac_one]
      | add x y hx hy =>
        rw [(pvGalExt D A σ⁻¹).map_add, (pvGalExt D A σ).map_add, hx, hy]
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_smul' := fun c v => Subtype.ext (by
      change pvGalExt D A σ (c • v.val) = c • pvGalExt D A σ v.val
      rw [← algebraMap_smul L c v.val, ← algebraMap_smul L c (pvGalExt D A σ v.val), map_smul]) }

@[simp]
lemma pvGalSolAct_coe [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (σ : PVGal D A) (v : pvSolSpace D A dM) :
    (pvGalSolAct D A dM σ v).val = pvGalExt D A σ v.val := by rfl

/-- A `K`-subspace `W ≤ pvSolSpace D A dM` is *Galois-invariant* if it is stable under
`pvGalSolAct D A dM σ` for every `σ : PVGal D A`. -/
def IsGaloisInvariant [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (W : Submodule K (pvSolSpace D A dM)) : Prop :=
  ∀ (σ : PVGal D A) {v : pvSolSpace D A dM}, v ∈ W → pvGalSolAct D A dM σ v ∈ W

/-- A differential module `(M, ∇)` is *Galois-semisimple* (with respect to `PVGal D A`) if every
Galois-invariant `K`-subspace `W ≤ pvSolSpace D A dM` admits a Galois-invariant complement `W'`. -/
def IsGaloisSemisimple [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) : Prop :=
  ∀ W : Submodule K (pvSolSpace D A dM), IsGaloisInvariant D A dM W →
    ∃ W' : Submodule K (pvSolSpace D A dM),
      IsGaloisInvariant D A dM W' ∧ IsCompl W W'

private lemma basis_baseChange_repr_pvGalExt [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M ι : Type*} [AddCommGroup M] [Module L M]
    (b : Module.Basis ι L M) (σ : PVGal D A) (z : PVFrac D A ⊗[L] M) (j : ι) :
    (b.baseChange (PVFrac D A)).repr (pvGalExt D A σ z) j =
      pvGalFrac D A σ ((b.baseChange (PVFrac D A)).repr z j) := by
  classical
  let E := PVFrac D A
  let bE := b.baseChange E
  induction z using TensorProduct.inductionOn with
  | tmul f m =>
    have hm : m = ∑ r ∈ (b.repr m).support, b.repr m r • b r := by
      conv_lhs => rw [← b.linearCombination_repr m]
      rfl
    have htmul : ∀ (g : E), bE.repr (g ⊗ₜ[L] m) j = g * algebraMap L E (b.repr m j) := fun g => by
      conv_lhs => rw [hm, TensorProduct.tmul_sum, map_sum]
      change (FunLike.evalAddMonoidHom _ j) (∑ r ∈ (b.repr m).support,
        bE.repr (g ⊗ₜ[L] (b.repr m r • b r))) = _
      rw [map_sum]
      change ∑ r ∈ (b.repr m).support, bE.repr (g ⊗ₜ[L] (b.repr m r • b r)) j = _
      have hterm : ∀ r, bE.repr (g ⊗ₜ[L] (b.repr m r • b r)) j =
          if r = j then g * algebraMap L E (b.repr m r) else 0 := fun r => by
        have : g ⊗ₜ[L] (b.repr m r • b r) = (g * algebraMap L E (b.repr m r)) • bE r := by
          rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
            mul_comm g, ← Algebra.smul_def, TensorProduct.smul_tmul]
        rw [this, map_smul, bE.repr_self, smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases h : r = j
        · simp [h]
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl fun r _ => hterm r]
      by_cases hj : j ∈ (b.repr m).support
      · rw [Finset.sum_eq_single j (fun r _ hrj => by simp [hrj]) (fun h => absurd hj h)]; simp
      · rw [Finset.sum_eq_zero fun r hr => by simp [show r ≠ j from fun h => hj (h ▸ hr)],
          Finsupp.notMem_support_iff.mp hj, map_zero, mul_zero]
    rw [pvGalExt_tmul, htmul, htmul, map_mul, AlgEquiv.commutes]
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]

/-- The defining matrix system `DiffMod.ofMatrix D A` is split by `PVFrac D A`. -/
theorem isSplitByPV_ofMatrix [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) : IsSplitByPV D A (DiffMod.ofMatrix D A) := by
  let E := PVFrac D A
  let ι : PVRing D A →+* E := algebraMap (PVRing D A) E
  let sol : Fin n → pvSolSpace D A (DiffMod.ofMatrix D A) := fun j =>
    ⟨∑ i : Fin n, ι (pvFundMat D A i j) ⊗ₜ[L] (Pi.single i (1 : L) : Fin n → L), by
      rw [mem_pvSolSpace, map_sum]
      have hterm : ∀ i : Fin n,
          pvExtNabla D A (DiffMod.ofMatrix D A)
            (ι (pvFundMat D A i j) ⊗ₜ[L] (Pi.single i (1 : L) : Fin n → L)) =
          (∑ k : Fin n, (algebraMap L E (A i k) * ι (pvFundMat D A k j)) ⊗ₜ[L]
            (Pi.single i (1 : L) : Fin n → L)) +
          ι (pvFundMat D A i j) ⊗ₜ[L]
            (-(∑ r : Fin n, A r i • (Pi.single r (1 : L) : Fin n → L))) := fun i => by
        rw [pvExtNabla_tmul, pvFracDeriv_algebraMap_ring, pvFundMat_deriv]
        congr 1
        · rw [map_sum, TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, ← IsScalarTower.algebraMap_apply L (PVRing D A) E]
        · congr 1
          ext r
          rw [DiffMod.ofMatrix_nabla]
          simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          have hD : D (if r = i then (1 : L) else 0) = 0 := by
            split_ifs
            · exact D.map_one_eq_zero
            · exact map_zero D
          rw [hD, zero_sub]
          congr 1
          rw [Finset.sum_eq_single i (fun k _ hki => by simp [hki])
            (fun h => absurd (Finset.mem_univ i) h),
            Finset.sum_eq_single r (fun k _ hkr => by simp [Ne.symm hkr])
              (fun h => absurd (Finset.mem_univ r) h)]
          simp
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
      have h2 : ∑ i : Fin n, ι (pvFundMat D A i j) ⊗ₜ[L]
          (-(∑ r : Fin n, A r i • (Pi.single r (1 : L) : Fin n → L))) =
          -(∑ i : Fin n, ∑ k : Fin n,
            (algebraMap L E (A i k) * ι (pvFundMat D A k j)) ⊗ₜ[L]
              (Pi.single i (1 : L) : Fin n → L)) := by
        have h2a : ∀ i : Fin n, ι (pvFundMat D A i j) ⊗ₜ[L]
            (-(∑ r : Fin n, A r i • (Pi.single r (1 : L) : Fin n → L))) =
            ∑ r : Fin n, -((algebraMap L E (A r i) * ι (pvFundMat D A i j)) ⊗ₜ[L]
              (Pi.single r (1 : L) : Fin n → L)) := fun i => by
          rw [TensorProduct.tmul_neg, TensorProduct.tmul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => congrArg Neg.neg ?_
          rw [← TensorProduct.smul_tmul, Algebra.smul_def]
        rw [Finset.sum_congr rfl fun i _ => h2a i, Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_neg_distrib]
      rw [h2, add_neg_cancel]⟩
  intro z
  change z ∈ (pvSolEval D A (DiffMod.ofMatrix D A)).range
  induction z using TensorProduct.inductionOn with
  | tmul f v =>
    have hv : v = ∑ r : Fin n, v r • (Pi.single r (1 : L) : Fin n → L) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    refine ⟨∑ j : Fin n, (f * algebraMap L E (v r) * ι (pvFundMatInv D A j r)) ⊗ₜ[K] sol j, ?_⟩
    rw [map_sum]
    have hterm : ∀ j : Fin n,
        pvSolEval D A (DiffMod.ofMatrix D A)
          ((f * algebraMap L E (v r) * ι (pvFundMatInv D A j r)) ⊗ₜ[K] sol j) =
        ∑ i : Fin n, (f * algebraMap L E (v r) * ι (pvFundMatInv D A j r) *
          ι (pvFundMat D A i j)) ⊗ₜ[L] (Pi.single i (1 : L) : Fin n → L) := fun j => by
      rw [pvSolEval_tmul]
      change (f * algebraMap L E (v r) * ι (pvFundMatInv D A j r)) •
        ∑ i : Fin n, ι (pvFundMat D A i j) ⊗ₜ[L] (Pi.single i (1 : L) : Fin n → L) = _
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul]
    have hinner : ∀ i : Fin n,
        ∑ j : Fin n, (f * algebraMap L E (v r) * ι (pvFundMatInv D A j r) *
          ι (pvFundMat D A i j)) ⊗ₜ[L] (Pi.single i (1 : L) : Fin n → L) =
        (f * algebraMap L E (v r) * ι ((1 : Matrix (Fin n) (Fin n) (PVRing D A)) i r)) ⊗ₜ[L]
          (Pi.single i (1 : L) : Fin n → L) := fun i => by
      rw [← TensorProduct.sum_tmul]
      congr 1
      have hmul : ∑ j : Fin n, pvFundMat D A i j * pvFundMatInv D A j r =
          (1 : Matrix (Fin n) (Fin n) (PVRing D A)) i r := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) (PVRing D A) => M i r)
          (pvFundMat_mul_inv D A)
        rw [Matrix.mul_apply] at h; exact h
      rw [← hmul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_comm,
      Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_eq_single r
        (fun i _ hir => by
          rw [Matrix.one_apply_ne hir, map_zero, mul_zero, TensorProduct.zero_tmul])
        (fun h => absurd (Finset.mem_univ r) h),
      Matrix.one_apply_eq, map_one, mul_one, mul_comm f, ← Algebra.smul_def,
      TensorProduct.smul_tmul]
  | add x y hx hy => exact add_mem hx hy

/-- Direct sums of split differential modules are split. -/
theorem isSplitByPV_prod [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁]
    [AddCommGroup M₂] [Module L M₂] {dM₁ : DiffMod K L D M₁} {dM₂ : DiffMod K L D M₂}
    (h₁ : IsSplitByPV D A dM₁) (h₂ : IsSplitByPV D A dM₂) :
    IsSplitByPV D A (dM₁.prod dM₂) := by
  let E := PVFrac D A
  let inl : E ⊗[L] M₁ →ₗ[E] E ⊗[L] (M₁ × M₂) :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id (LinearMap.inl L M₁ M₂)
  let inr : E ⊗[L] M₂ →ₗ[E] E ⊗[L] (M₁ × M₂) :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id (LinearMap.inr L M₁ M₂)
  have hinl_sol : ∀ v : pvSolSpace D A dM₁, inl v.val ∈ pvSolSpace D A (dM₁.prod dM₂) := fun v => by
    rw [mem_pvSolSpace]
    have hcomm : ∀ z : E ⊗[L] M₁,
        pvExtNabla D A (dM₁.prod dM₂) (inl z) = inl (pvExtNabla D A dM₁ z) := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul f m =>
        change pvExtNabla D A (dM₁.prod dM₂) (f ⊗ₜ[L] (m, 0)) =
          inl (pvFracDeriv D A f ⊗ₜ[L] m + f ⊗ₜ[L] dM₁.nabla m)
        rw [pvExtNabla_tmul, map_add]; simp [inl, DiffMod.prod_nabla]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hcomm, v.property, map_zero]
  have hinr_sol : ∀ v : pvSolSpace D A dM₂, inr v.val ∈ pvSolSpace D A (dM₁.prod dM₂) := fun v => by
    rw [mem_pvSolSpace]
    have hcomm : ∀ z : E ⊗[L] M₂,
        pvExtNabla D A (dM₁.prod dM₂) (inr z) = inr (pvExtNabla D A dM₂ z) := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul f m =>
        change pvExtNabla D A (dM₁.prod dM₂) (f ⊗ₜ[L] (0, m)) =
          inr (pvFracDeriv D A f ⊗ₜ[L] m + f ⊗ₜ[L] dM₂.nabla m)
        rw [pvExtNabla_tmul, map_add]; simp [inr, DiffMod.prod_nabla]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hcomm, v.property, map_zero]
  let liftInl : E ⊗[K] pvSolSpace D A dM₁ →ₗ[E] E ⊗[K] pvSolSpace D A (dM₁.prod dM₂) :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id
      { toFun := fun v => ⟨inl v.val, hinl_sol v⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun c v => Subtype.ext (by
          change inl (c • v.val) = c • inl v.val
          rw [← algebraMap_smul E c v.val, ← algebraMap_smul E c (inl v.val), map_smul]) }
  let liftInr : E ⊗[K] pvSolSpace D A dM₂ →ₗ[E] E ⊗[K] pvSolSpace D A (dM₁.prod dM₂) :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id
      { toFun := fun v => ⟨inr v.val, hinr_sol v⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun c v => Subtype.ext (by
          change inr (c • v.val) = c • inr v.val
          rw [← algebraMap_smul E c v.val, ← algebraMap_smul E c (inr v.val), map_smul]) }
  have hcompat₁ : ∀ t : E ⊗[K] pvSolSpace D A dM₁,
      pvSolEval D A (dM₁.prod dM₂) (liftInl t) = inl (pvSolEval D A dM₁ t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul f v => change f • inl v.val = inl (f • v.val); rw [map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcompat₂ : ∀ t : E ⊗[K] pvSolSpace D A dM₂,
      pvSolEval D A (dM₁.prod dM₂) (liftInr t) = inr (pvSolEval D A dM₂ t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul f v => change f • inr v.val = inr (f • v.val); rw [map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro z
  change z ∈ (pvSolEval D A (dM₁.prod dM₂)).range
  induction z using TensorProduct.inductionOn with
  | tmul f p =>
    have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    rw [hp, TensorProduct.tmul_add]
    obtain ⟨t₁, ht₁⟩ := h₁ (f ⊗ₜ[L] p.1)
    obtain ⟨t₂, ht₂⟩ := h₂ (f ⊗ₜ[L] p.2)
    refine add_mem ⟨liftInl t₁, ?_⟩ ⟨liftInr t₂, ?_⟩
    · rw [hcompat₁, ht₁]; rfl
    · rw [hcompat₂, ht₂]; rfl
  | add x y hx hy => exact add_mem hx hy

/-- Tensor products of split differential modules are split. -/
theorem isSplitByPV_tensorProduct [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁]
    [AddCommGroup M₂] [Module L M₂] {dM₁ : DiffMod K L D M₁} {dM₂ : DiffMod K L D M₂}
    (h₁ : IsSplitByPV D A dM₁) (h₂ : IsSplitByPV D A dM₂) :
    IsSplitByPV D A (dM₁.tensorProduct dM₂) :=
  isSplit_tensorProduct_aux D (pvFracDeriv D A) (pvFracDeriv_algebraMap_field D A) h₁ h₂

/-- Duals of finite-dimensional split differential modules are split. -/
theorem isSplitByPV_dual [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    {dM : DiffMod K L D M} (hsplit : IsSplitByPV D A dM) :
    IsSplitByPV D A dM.dual :=
  isSplit_dual_aux D (pvFracDeriv D A) (pvFracDeriv_algebraMap_field D A)
    (fun _ hr => const_eq_K_pvFrac D hconst A hr) dM hsplit

/-- **Pivot-basis Galois descent**: any Galois-invariant `E`-subspace `U ≤ E ⊗[L] M` of a
finite-dimensional `L`-vector space `M` is of the form `U = span_E (image (1 ⊗ ·) N)` for a
unique `L`-subspace `N ≤ M`. -/
theorem pivot_basis_descent [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (U : Submodule (PVFrac D A) (PVFrac D A ⊗[L] M))
    (hU : ∀ (σ : PVGal D A) {z : PVFrac D A ⊗[L] M}, z ∈ U → pvGalExt D A σ z ∈ U) :
    ∃ N : Submodule L M,
      U = Submodule.span (PVFrac D A) ((fun m : M => (1 : PVFrac D A) ⊗ₜ[L] m) '' (N : Set M)) := by
  classical
  let E := PVFrac D A
  let b := Module.Basis.ofVectorSpace L M
  have : Finite (Module.Basis.ofVectorSpaceIndex L M) := Module.Finite.finite_basis b
  let : Fintype (Module.Basis.ofVectorSpaceIndex L M) := Fintype.ofFinite _
  let ι := Module.Basis.ofVectorSpaceIndex L M
  let bE := b.baseChange E
  let N : Submodule L M :=
    { carrier := {m : M | (1 : E) ⊗ₜ[L] m ∈ U}
      add_mem' := fun {x y} hx hy => by
        change (1 : E) ⊗ₜ[L] (x + y) ∈ U
        rw [TensorProduct.tmul_add]; exact U.add_mem hx hy
      zero_mem' := by
        change (1 : E) ⊗ₜ[L] (0 : M) ∈ U
        rw [TensorProduct.tmul_zero]; exact U.zero_mem
      smul_mem' := fun l m hm => by
        change (1 : E) ⊗ₜ[L] (l • m) ∈ U
        have : (1 : E) ⊗ₜ[L] (l • m) = algebraMap L E l • ((1 : E) ⊗ₜ[L] m) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← mul_one (algebraMap L E l),
            ← Algebra.smul_def, TensorProduct.smul_tmul]
        rw [this]; exact U.smul_mem _ hm }
  refine ⟨N, le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨_, hm, hr⟩ => hr ▸ hm)⟩
  have hgen := span_of_min_support bE U (fun w => ∃ m ∈ N, (1 : E) ⊗ₜ[L] m = w)
    fun u huU hu0 j₀ hj₀ hmin => by
      have huj₀ : bE.repr u j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀
      let u' : E ⊗[L] M := (bE.repr u j₀)⁻¹ • u
      have hu'U : u' ∈ U := U.smul_mem _ huU
      have hu'_j₀ : bE.repr u' j₀ = 1 := by
        simp only [u', map_smul, smul_apply, smul_eq_mul, inv_mul_cancel₀ huj₀]
      have hu'_supp : (bE.repr u').support = (bE.repr u).support := by
        ext j
        rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
        simp only [u', map_smul, smul_apply, smul_eq_mul, mul_ne_zero_iff,
          and_iff_right (inv_ne_zero huj₀)]
      have hu'_fixed : ∀ σ : PVGal D A, pvGalExt D A σ u' = u' := fun σ => by
        by_contra hne
        let diff : E ⊗[L] M := pvGalExt D A σ u' - u'
        have hdiff0 : diff ≠ 0 := sub_ne_zero.mpr hne
        have hdiff_coord : ∀ j, bE.repr diff j = pvGalFrac D A σ (bE.repr u' j) - bE.repr u' j :=
          fun j => by
            dsimp only [diff, bE]
            rw [map_sub, sub_apply, basis_baseChange_repr_pvGalExt]
        refine hmin diff (U.sub_mem (hU σ hu'U) hu'U) hdiff0 ?_
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j₀, hj₀, by simp [hdiff_coord, hu'_j₀]⟩
        · intro j hj
          rw [Finsupp.mem_support_iff, hdiff_coord] at hj
          by_contra hjnot
          have h0 : bE.repr u' j = 0 := Finsupp.notMem_support_iff.mp (hu'_supp ▸ hjnot)
          rw [h0, map_zero, sub_self] at hj
          exact hj rfl
      have hu'_coords_L : ∀ j : ι, ∃ l : L, algebraMap L E l = bE.repr u' j := fun j =>
        pvFrac_fixed_eq_L D hconst A fun σ => by
          dsimp only [bE]
          rw [← basis_baseChange_repr_pvGalExt, hu'_fixed σ]
      let m₀ : M := ∑ j : ι, (hu'_coords_L j).choose • b j
      have hu'_eq : (1 : E) ⊗ₜ[L] m₀ = u' := by
        apply bE.repr.injective
        ext j
        simp only [m₀, TensorProduct.tmul_sum, map_sum]
        change (FunLike.evalAddMonoidHom _ j)
          (∑ r : ι, bE.repr ((1 : E) ⊗ₜ[L] ((hu'_coords_L r).choose • b r))) = _
        rw [map_sum]
        change ∑ r : ι, bE.repr ((1 : E) ⊗ₜ[L] ((hu'_coords_L r).choose • b r)) j = _
        have hterm : ∀ r : ι, bE.repr ((1 : E) ⊗ₜ[L] ((hu'_coords_L r).choose • b r)) j =
            if r = j then bE.repr u' r else 0 := fun r => by
          have hl : algebraMap L E (hu'_coords_L r).choose = bE.repr u' r :=
            (hu'_coords_L r).choose_spec
          have : (1 : E) ⊗ₜ[L] ((hu'_coords_L r).choose • b r) = bE.repr u' r • bE r := by
            rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
              ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hl]
          rw [this, map_smul, bE.repr_self, smul_apply, Finsupp.single_apply, smul_eq_mul]
          by_cases h : r = j
          · simp [h]
          · simp [h, Ne.symm h]
        rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_eq_single j
          (fun r _ hrj => by simp [hrj]) (fun h => absurd (Finset.mem_univ j) h)]
        simp
      exact ⟨m₀, show (1 : E) ⊗ₜ[L] m₀ ∈ U from hu'_eq.symm ▸ hu'U, hu'_eq⟩
  exact hgen.trans (Submodule.span_mono fun _ ⟨_, m, hm, heq⟩ => ⟨m, hm, heq⟩)

/-- Map a differential submodule `N : DiffSubmodule dM` to its Galois-invariant solution subspace
`V(N) ≤ pvSolSpace D A dM`. -/
noncomputable def diffToGaloisSubspace [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (N : DiffSubmodule dM) : Submodule K (pvSolSpace D A dM) :=
  (Submodule.span (PVFrac D A)
    ((fun m : M => (1 : PVFrac D A) ⊗ₜ[L] m) '' (N.toSubmodule : Set M))).restrictScalars K
    |>.comap (pvSolSpace D A dM).subtype

lemma diffToGaloisSubspace_invariant [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (N : DiffSubmodule dM) :
    IsGaloisInvariant D A dM (diffToGaloisSubspace D A dM N) := by
  let E := PVFrac D A
  intro σ v hv
  have hgen : ∀ z ∈ Submodule.span E
      ((fun m : M => (1 : E) ⊗ₜ[L] m) '' (N.toSubmodule : Set M)),
      pvGalExt D A σ z ∈ Submodule.span E
        ((fun m : M => (1 : E) ⊗ₜ[L] m) '' (N.toSubmodule : Set M)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, hm, rfl⟩
      rw [pvGalExt_tmul, map_one]
      exact Submodule.subset_span ⟨m, hm, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul f x _ hx => rw [pvGalExt_smul]; exact Submodule.smul_mem _ _ hx
  exact hgen v.val hv

/-- Map a Galois-invariant `K`-subspace `W ≤ pvSolSpace D A dM` to the differential submodule
`N(W) = {m ∈ M | 1 ⊗ m ∈ span_E W}` of `(M, ∇)`. -/
noncomputable def galoisToDiffSubmodule [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (W : Submodule K (pvSolSpace D A dM)) : DiffSubmodule dM where
  toSubmodule :=
    { carrier := {m : M | (1 : PVFrac D A) ⊗ₜ[L] m ∈
        Submodule.span (PVFrac D A) ((pvSolSpace D A dM).subtype '' (W : Set _))}
      add_mem' := fun {x y} hx hy => by
        change (1 : PVFrac D A) ⊗ₜ[L] (x + y) ∈
          Submodule.span (PVFrac D A) ((pvSolSpace D A dM).subtype '' (W : Set _))
        rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy
      zero_mem' := by
        change (1 : PVFrac D A) ⊗ₜ[L] (0 : M) ∈
          Submodule.span (PVFrac D A) ((pvSolSpace D A dM).subtype '' (W : Set _))
        rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      smul_mem' := fun l m hm => by
        change (1 : PVFrac D A) ⊗ₜ[L] (l • m) ∈
          Submodule.span (PVFrac D A) ((pvSolSpace D A dM).subtype '' (W : Set _))
        have : (1 : PVFrac D A) ⊗ₜ[L] (l • m) =
            algebraMap L (PVFrac D A) l • ((1 : PVFrac D A) ⊗ₜ[L] m) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
            ← mul_one (algebraMap L (PVFrac D A) l), ← Algebra.smul_def, TensorProduct.smul_tmul]
        rw [this]; exact Submodule.smul_mem _ _ hm }
  nabla_mem' := fun {m} hm => by
    let E := PVFrac D A
    have hmem : (1 : E) ⊗ₜ[L] m ∈
        Submodule.span E ((pvSolSpace D A dM).subtype '' (W : Set _)) := hm
    have hnabla_mem : ∀ z ∈ Submodule.span E ((pvSolSpace D A dM).subtype '' (W : Set _)),
        pvExtNabla D A dM z ∈ Submodule.span E ((pvSolSpace D A dM).subtype '' (W : Set _)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨v, _, rfl⟩
        change pvExtNabla D A dM v.val ∈ _
        rw [v.property]; exact Submodule.zero_mem _
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul f x hx_mem hx =>
        rw [pvExtNabla_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx_mem) (Submodule.smul_mem _ _ hx)
    have h1 := hnabla_mem ((1 : E) ⊗ₜ[L] m) hmem
    rw [pvExtNabla_tmul, (pvFracDeriv D A).map_one_eq_zero, TensorProduct.zero_tmul, zero_add] at h1
    exact h1

/-- Differential submodules of a finite-dimensional split differential module are split. -/
theorem isSplitByPV_diffSubmodule [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    {dM : DiffMod K L D M} (hsplit : IsSplitByPV D A dM) (N : DiffSubmodule dM) :
    IsSplitByPV D A N.restrict := by
  let E := PVFrac D A
  let inc : E ⊗[L] N.toSubmodule →ₗ[E] E ⊗[L] M :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id N.toSubmodule.subtype
  have hinc_inj : Function.Injective inc :=
    Module.Flat.lTensor_preserves_injective_linearMap N.toSubmodule.subtype
      (Submodule.subtype_injective _)
  have hinc_nabla : ∀ z : E ⊗[L] N.toSubmodule,
      pvExtNabla D A dM (inc z) = inc (pvExtNabla D A N.restrict z) := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul f x =>
      change pvExtNabla D A dM (f ⊗ₜ[L] x.val) =
        inc (pvFracDeriv D A f ⊗ₜ[L] x + f ⊗ₜ[L] N.restrict.nabla x)
      rw [pvExtNabla_tmul, map_add]; rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hU_nabla : ∀ w ∈ inc.range, pvExtNabla D A dM w ∈ inc.range := by
    rintro _ ⟨z, rfl⟩
    exact ⟨pvExtNabla D A N.restrict z, (hinc_nabla z).symm⟩
  have hspan := span_sol_eq_aux D (pvFracDeriv D A) (pvFracDeriv_algebraMap_field D A)
    (fun _ hr => const_eq_K_pvFrac D hconst A hr) dM hsplit inc.range hU_nabla
  intro z
  change z ∈ (pvSolEval D A N.restrict).range
  have hz_mem : inc z ∈ Submodule.span E
      {w : E ⊗[L] M | w ∈ inc.range ∧ w ∈ pvSolSpace D A dM} := by
    change inc z ∈ Submodule.span E
      {w : E ⊗[L] M | w ∈ inc.range ∧ w ∈ LinearMap.ker (extNablaAux D (pvFracDeriv D A) _ dM)}
    rw [hspan]; exact ⟨z, rfl⟩
  have hpull : ∀ w ∈ Submodule.span E {w : E ⊗[L] M | w ∈ inc.range ∧ w ∈ pvSolSpace D A dM},
      ∃ t : E ⊗[K] pvSolSpace D A N.restrict, inc (pvSolEval D A N.restrict t) = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨u, rfl⟩, hx_sol⟩
      have hu_sol : u ∈ pvSolSpace D A N.restrict := by
        rw [mem_pvSolSpace]
        apply hinc_inj
        rw [← hinc_nabla, map_zero]
        exact hx_sol
      exact ⟨(1 : E) ⊗ₜ[K] ⟨u, hu_sol⟩, by rw [pvSolEval_tmul, one_smul]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨t₁, ht₁⟩; rcases hy with ⟨t₂, ht₂⟩
      exact ⟨t₁ + t₂, by rw [map_add, map_add, ht₁, ht₂]⟩
    | smul f x _ hx =>
      rcases hx with ⟨t, ht⟩
      exact ⟨f • t, by rw [map_smul, map_smul, ht]⟩
  obtain ⟨t, ht⟩ := hpull (inc z) hz_mem
  exact ⟨t, hinc_inj ht⟩

private lemma mem_span_one_tmul_iff {E M : Type*} [Field E] [Algebra L E] [AddCommGroup M]
    [Module L M] (N : Submodule L M) (m : M) :
    (1 : E) ⊗ₜ[L] m ∈ Submodule.span E ((fun x : M => (1 : E) ⊗ₜ[L] x) '' (N : Set M)) ↔
      m ∈ N := by
  constructor
  · intro hm
    classical
    obtain ⟨φ, hφ1⟩ := exists_linear_retract (F := L) (one_ne_zero : (1 : E) ≠ 0)
    let retract : E ⊗[L] M →ₗ[L] M :=
      (TensorProduct.lid L M).toLinearMap.comp (LinearMap.rTensor M φ)
    have hret_tmul : ∀ (f : E) (x : M), retract (f ⊗ₜ[L] x) = φ f • x := fun _ _ => rfl
    rw [Submodule.mem_span_set'] at hm
    rcases hm with ⟨k, c, g, hsum⟩
    have hret := congrArg retract hsum
    rw [map_sum] at hret
    have hmemN : retract ((1 : E) ⊗ₜ[L] m) ∈ N := by
      rw [← hret]
      refine Submodule.sum_mem N fun i _ => ?_
      rcases (g i).property with ⟨y, hy, hy_eq⟩
      rw [← hy_eq, TensorProduct.smul_tmul', smul_eq_mul, mul_one, hret_tmul]
      exact N.smul_mem _ hy
    rwa [hret_tmul, hφ1, one_smul] at hmemN
  · intro hm; exact Submodule.subset_span ⟨m, hm, rfl⟩

private lemma galoisToDiff_diffToGalois [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) (N : DiffSubmodule dM) :
    galoisToDiffSubmodule D A dM (diffToGaloisSubspace D A dM N) = N := by
  let E := PVFrac D A
  let V := pvSolSpace D A dM
  let embN : Submodule E (E ⊗[L] M) :=
    Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) '' (N.toSubmodule : Set M))
  have hU_nabla : ∀ z ∈ embN, pvExtNabla D A dM z ∈ embN := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, hm, rfl⟩
      rw [pvExtNabla_tmul, (pvFracDeriv D A).map_one_eq_zero, TensorProduct.zero_tmul, zero_add]
      exact Submodule.subset_span ⟨dM.nabla m, N.nabla_mem hm, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul f x hx_mem hx =>
      rw [pvExtNabla_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx_mem) (Submodule.smul_mem _ _ hx)
  have hspan_eq : Submodule.span E
      (V.subtype '' ((diffToGaloisSubspace D A dM N : Submodule K V) : Set V)) = embN := by
    have hset : V.subtype '' ((diffToGaloisSubspace D A dM N : Submodule K V) : Set V) =
        {z : E ⊗[L] M | z ∈ embN ∧ z ∈ V} := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨hv, v.property⟩
      · rintro ⟨hz1, hz2⟩; exact ⟨⟨z, hz2⟩, hz1, rfl⟩
    rw [hset]
    exact span_sol_eq_aux D (pvFracDeriv D A) (pvFracDeriv_algebraMap_field D A)
      (fun _ hr => const_eq_K_pvFrac D hconst A hr) dM hsplit embN hU_nabla
  apply DiffSubmodule.ext
  ext m
  change (1 : E) ⊗ₜ[L] m ∈ Submodule.span E _ ↔ m ∈ N.toSubmodule
  rw [hspan_eq]
  exact mem_span_one_tmul_iff N.toSubmodule m

private lemma diffToGalois_galoisToDiff [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (W : Submodule K (pvSolSpace D A dM))
    (hW : IsGaloisInvariant D A dM W) :
    diffToGaloisSubspace D A dM (galoisToDiffSubmodule D A dM W) = W := by
  let E := PVFrac D A
  let V := pvSolSpace D A dM
  let U : Submodule E (E ⊗[L] M) := Submodule.span E (V.subtype '' (W : Set V))
  have hU_gal : ∀ (σ : PVGal D A) {z : E ⊗[L] M}, z ∈ U → pvGalExt D A σ z ∈ U := fun σ z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨v, hv, rfl⟩
      exact Submodule.subset_span ⟨pvGalSolAct D A dM σ v, hW σ hv, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul f x _ hx => rw [pvGalExt_smul]; exact Submodule.smul_mem _ _ hx
  obtain ⟨N₀, hN₀⟩ := pivot_basis_descent D hconst A U hU_gal
  have hN_eq : (galoisToDiffSubmodule D A dM W).toSubmodule = N₀ := by
    ext m
    change (1 : E) ⊗ₜ[L] m ∈ U ↔ m ∈ N₀
    rw [hN₀]
    exact mem_span_one_tmul_iff N₀ m
  have hU_eq : Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) ''
      ((galoisToDiffSubmodule D A dM W).toSubmodule : Set M)) = U := by
    rw [hN_eq]; exact hN₀.symm
  ext v
  change v.val ∈ Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) ''
      ((galoisToDiffSubmodule D A dM W).toSubmodule : Set M)) ↔ v ∈ W
  rw [hU_eq]
  constructor
  · intro hvU
    classical
    obtain ⟨φ, hφ1⟩ := exists_linear_retract (F := K) (one_ne_zero : (1 : E) ≠ 0)
    let retractV : E ⊗[K] V →ₗ[K] V :=
      (TensorProduct.lid K V).toLinearMap.comp (LinearMap.rTensor V φ)
    have hret_tmul : ∀ (f : E) (w : V), retractV (f ⊗ₜ[K] w) = φ f • w := fun _ _ => rfl
    let S : Set (PVFrac D A ⊗[K] pvSolSpace D A dM) :=
      (fun w : pvSolSpace D A dM => (1 : PVFrac D A) ⊗ₜ[K] w) '' (W : Set _)
    have hmap_img : U = Submodule.map (pvSolEval D A dM) (Submodule.span (PVFrac D A) S) := by
      rw [Submodule.map_span]
      apply congrArg (Submodule.span (PVFrac D A))
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(1 : PVFrac D A) ⊗ₜ[K] w, ⟨w, hw, rfl⟩, by rw [pvSolEval_tmul, one_smul]; rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, by rw [pvSolEval_tmul, one_smul]; rfl⟩
    have hv_in : (1 : PVFrac D A) ⊗ₜ[K] v ∈ Submodule.span (PVFrac D A) S := by
      rw [hmap_img] at hvU
      rcases hvU with ⟨t, ht, htv⟩
      have ht_eq : t = (1 : PVFrac D A) ⊗ₜ[K] v :=
        pvSolEval_injective D hconst A dM (by rw [htv, pvSolEval_tmul, one_smul])
      exact ht_eq ▸ ht
    rw [Submodule.mem_span_set'] at hv_in
    rcases hv_in with ⟨k, c, g, hsum⟩
    have hret := congrArg retractV hsum
    rw [map_sum] at hret
    have hmemW : retractV ((1 : E) ⊗ₜ[K] v) ∈ W := by
      rw [← hret]
      refine Submodule.sum_mem W fun i _ => ?_
      rcases (g i).property with ⟨w, hw, hw_eq⟩
      rw [← hw_eq, TensorProduct.smul_tmul', smul_eq_mul, mul_one, hret_tmul]
      exact W.smul_mem _ hw
    rwa [hret_tmul, hφ1, one_smul] at hmemW
  · intro hvW; exact Submodule.subset_span ⟨v, hvW, rfl⟩

/-- **Picard–Vessiot Galois correspondence for submodules**: for any finite-dimensional differential
module `(M, ∇)` split by `PVFrac D A`, `DiffSubmodule dM` is order-isomorphic to the lattice of
Galois-invariant `K`-subspaces of `pvSolSpace D A dM`. -/
noncomputable def diffSubmoduleOrderIso [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) :
    DiffSubmodule dM ≃o
      {W : Submodule K (pvSolSpace D A dM) // IsGaloisInvariant D A dM W} where
  toFun N := ⟨diffToGaloisSubspace D A dM N, diffToGaloisSubspace_invariant D A dM N⟩
  invFun W := galoisToDiffSubmodule D A dM W.val
  left_inv := galoisToDiff_diffToGalois D hconst A dM hsplit
  right_inv W := Subtype.ext (diffToGalois_galoisToDiff D hconst A dM W.val W.property)
  map_rel_iff' {N₁ N₂} := by
    constructor
    · intro h
      have hle : (galoisToDiffSubmodule D A dM (diffToGaloisSubspace D A dM N₁)).toSubmodule ≤
          (galoisToDiffSubmodule D A dM (diffToGaloisSubspace D A dM N₂)).toSubmodule :=
        fun _ hm => Submodule.span_mono (Set.image_mono h) hm
      rw [galoisToDiff_diffToGalois D hconst A dM hsplit N₁,
        galoisToDiff_diffToGalois D hconst A dM hsplit N₂] at hle
      exact hle
    · intro h _ hv
      exact Submodule.span_mono (Set.image_mono h) hv

lemma diffSubmoduleOrderIso_apply_val [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) (N : DiffSubmodule dM) :
    (diffSubmoduleOrderIso D hconst A dM hsplit N).val = diffToGaloisSubspace D A dM N := by rfl

lemma diffSubmodule_iff_galoisInvariant [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM)
    (W : Submodule K (pvSolSpace D A dM)) :
    IsGaloisInvariant D A dM W ↔ ∃ N : DiffSubmodule dM, diffToGaloisSubspace D A dM N = W := by
  constructor
  · intro hW
    let e := diffSubmoduleOrderIso D hconst A dM hsplit
    refine ⟨e.symm ⟨W, hW⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨W, hW⟩)
  · rintro ⟨N, rfl⟩
    exact diffToGaloisSubspace_invariant D A dM N

private lemma lattice_compl_iff_of_orderIso {α β : Type*} [Lattice α] [BoundedOrder α]
    [Lattice β] [BoundedOrder β] (P : β → Prop)
    (hP_inf : ∀ x y, P x → P y → P (x ⊓ y)) (hP_sup : ∀ x y, P x → P y → P (x ⊔ y))
    (e : α ≃o {x : β // P x}) (hebot : (e ⊥).val = ⊥) (hetop : (e ⊤).val = ⊤) :
    (∀ a : α, ∃ a' : α, a ⊓ a' = ⊥ ∧ a ⊔ a' = ⊤) ↔
      (∀ b : β, P b → ∃ b' : β, P b' ∧ IsCompl b b') := by
  have hbot : ∀ a : α, a = ⊥ ↔ (e a).val = ⊥ := fun a =>
    ⟨fun h => by rw [h, hebot], fun h => e.injective (Subtype.ext (h.trans hebot.symm))⟩
  have htop : ∀ a : α, a = ⊤ ↔ (e a).val = ⊤ := fun a =>
    ⟨fun h => by rw [h, hetop], fun h => e.injective (Subtype.ext (h.trans hetop.symm))⟩
  have hinf : ∀ a₁ a₂ : α, (e (a₁ ⊓ a₂)).val = (e a₁).val ⊓ (e a₂).val := fun a₁ a₂ => by
    apply le_antisymm
    · exact le_inf (e.monotone inf_le_left) (e.monotone inf_le_right)
    · have hinv : P ((e a₁).val ⊓ (e a₂).val) := hP_inf _ _ (e a₁).property (e a₂).property
      let a₃ := e.symm ⟨(e a₁).val ⊓ (e a₂).val, hinv⟩
      have ha₃ : (e a₃).val = (e a₁).val ⊓ (e a₂).val := congrArg Subtype.val (e.apply_symm_apply _)
      have h1 : a₃ ≤ a₁ := e.le_iff_le.mp (show (e a₃).val ≤ (e a₁).val from ha₃ ▸ inf_le_left)
      have h2 : a₃ ≤ a₂ := e.le_iff_le.mp (show (e a₃).val ≤ (e a₂).val from ha₃ ▸ inf_le_right)
      have h3 : (e a₃).val ≤ (e (a₁ ⊓ a₂)).val := e.monotone (le_inf h1 h2)
      rwa [ha₃] at h3
  have hsup : ∀ a₁ a₂ : α, (e (a₁ ⊔ a₂)).val = (e a₁).val ⊔ (e a₂).val := fun a₁ a₂ => by
    apply le_antisymm
    · have hinv : P ((e a₁).val ⊔ (e a₂).val) := hP_sup _ _ (e a₁).property (e a₂).property
      let a₃ := e.symm ⟨(e a₁).val ⊔ (e a₂).val, hinv⟩
      have ha₃ : (e a₃).val = (e a₁).val ⊔ (e a₂).val := congrArg Subtype.val (e.apply_symm_apply _)
      have h1 : a₁ ≤ a₃ := e.le_iff_le.mp (show (e a₁).val ≤ (e a₃).val from ha₃ ▸ le_sup_left)
      have h2 : a₂ ≤ a₃ := e.le_iff_le.mp (show (e a₂).val ≤ (e a₃).val from ha₃ ▸ le_sup_right)
      have h3 : (e (a₁ ⊔ a₂)).val ≤ (e a₃).val := e.monotone (sup_le h1 h2)
      rwa [ha₃] at h3
    · exact sup_le (e.monotone le_sup_left) (e.monotone le_sup_right)
  constructor
  · intro hss b hb
    let a := e.symm ⟨b, hb⟩
    have ha : (e a).val = b := congrArg Subtype.val (e.apply_symm_apply _)
    obtain ⟨a', h1, h2⟩ := hss a
    refine ⟨(e a').val, (e a').property, isCompl_iff.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr
        ?_⟩⟩
    · rw [← ha, ← hinf]; exact (hbot (a ⊓ a')).mp h1
    · rw [← ha, ← hsup]; exact (htop (a ⊔ a')).mp h2
  · intro hss a
    obtain ⟨b', hb', hcompl⟩ := hss (e a).val (e a).property
    let a' := e.symm ⟨b', hb'⟩
    have hb'_eq : (e a').val = b' := congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨a', (hbot (a ⊓ a')).mpr ?_, (htop (a ⊔ a')).mpr ?_⟩
    · rw [hinf, hb'_eq]; exact disjoint_iff.mp hcompl.disjoint
    · rw [hsup, hb'_eq]; exact codisjoint_iff.mp hcompl.codisjoint

/-- **Semisimplicity Equivalence Theorem**: for any finite-dimensional differential module `(M, ∇)`
split by the Picard–Vessiot field `PVFrac D A`, `(M, ∇)` is semisimple as a differential module
if and only if its solution space `V(M)` is semisimple as a `PVGal D A`-representation. -/
theorem isDiffSemisimple_iff_galoisSemisimple [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) :
    IsDiffSemisimple dM ↔ IsGaloisSemisimple D A dM := by
  let E := PVFrac D A
  have hebot : (diffSubmoduleOrderIso D hconst A dM hsplit ⊥).val = ⊥ := by
    ext v
    change v.val ∈ Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) '' ((⊥ : Submodule L M) :
      Set M)) ↔ v = 0
    have hset : ((fun m : M => (1 : E) ⊗ₜ[L] m) '' ((⊥ : Submodule L M) : Set M)) = {0} := by
      ext z
      simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_bot, Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, rfl, rfl⟩; simp
      · rintro rfl; exact ⟨0, rfl, by simp⟩
    rw [hset, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hetop : (diffSubmoduleOrderIso D hconst A dM hsplit ⊤).val = ⊤ := by
    ext v
    simp only [Submodule.mem_top, iff_true]
    change v.val ∈ Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) '' ((⊤ : Submodule L M) :
      Set M))
    have hall : ∀ z : E ⊗[L] M, z ∈ Submodule.span E
        ((fun m : M => (1 : E) ⊗ₜ[L] m) '' ((⊤ : Submodule L M) : Set M)) := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul f m =>
        have : f ⊗ₜ[L] m = f • ((1 : E) ⊗ₜ[L] m) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, trivial, rfl⟩)
      | add x y hx hy => exact Submodule.add_mem _ hx hy
    exact hall v.val
  exact lattice_compl_iff_of_orderIso (IsGaloisInvariant D A dM)
    (fun _ _ h₁ h₂ σ _ hv => ⟨h₁ σ hv.1, h₂ σ hv.2⟩)
    (fun _ _ h₁ h₂ σ _ hv => by
      rw [Submodule.mem_sup] at hv ⊢
      rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      exact ⟨pvGalSolAct D A dM σ v₁, h₁ σ hv₁, pvGalSolAct D A dM σ v₂, h₂ σ hv₂,
        (map_add _ _ _).symm⟩)
    (diffSubmoduleOrderIso D hconst A dM hsplit) hebot hetop

end SolutionSpaces

end Dwork
