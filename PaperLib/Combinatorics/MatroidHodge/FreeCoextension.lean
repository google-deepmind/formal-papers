module

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Subspace Realizations, Free Extensions, Free Coextensions, and Brylawski's Identity

Linear subspace realizations `Submodule.realizedMatroid`, real-to-complex scalar extension,
reduced Whitney counts `Matroid.reducedWhitneyCount`, independent-set `h`-vectors
`Matroid.indepHVector`, independent-set counts `Matroid.indepCount`, Hoggar binomial shifts,
(under standard Lean axioms) strict positivity of `Matroid.reducedCharCoeff`, and Lenz–Brylawski
free
extensions
and free coextensions with Brylawski's identity and infinite-field representability closure.

## Main declarations
- `Submodule.realizedMatroid`, `Submodule.realizedMatroid_ground`,
  `Submodule.realizedMatroid_indep_iff`, `Submodule.realizedMatroid_isRepresentableOver`,
  `Submodule.realizedMatroid_rank_eq_finrank`, `Submodule.realizedMatroid_isLoop_iff`,
  `Submodule.realizedMatroid_loopless_iff`, `Submodule.realizedMatroidIsoOfCoordEquiv`,
  `Matroid.isRepresentableOver_iff_exists_isIso_realizedMatroid`,
  `Matroid.IsRepresentableOver.complex_of_real`.
- `Matroid.reducedWhitneyCount`, `Matroid.indepHVector`, `Matroid.indepCount`,
  `Matroid.tuttePoly_freeOn`, `Matroid.reducedWhitneyCount_freeOn`,
  `Matroid.eval_one_zero_tuttePoly_eq_unsignedWhitneyFirst_rank`,
  `Matroid.reducedWhitneyCount_rank_sub_one_eq_crapoBeta`,
  `Matroid.unsignedWhitneyFirst_eq_sum_reducedWhitneyCount`,
  `Matroid.indepCount_eq_sum_indepHVector`, `Matroid.reducedCharCoeff_pos`,
  `Matroid.reducedCharCoeff_nonneg`, `Matroid.hasNoInternalZerosFin_reducedCharCoeff`.
- `Matroid.freeExtend`, `Matroid.freeCoextend`, `Matroid.freeExtend_finite`,
  `Matroid.freeCoextend_finite`, `Matroid.freeCoextend_rank`, `Matroid.freeCoextend_loopless`,
  `Matroid.freeCoextend_nonempty`, `Matroid.reducedWhitneyCount_freeCoextend_eq_indepHVector`,
  `Matroid.IsRepresentableOver.freeExtend`, `Matroid.IsRepresentableOver.freeCoextend`.
-/

@[expose] public section

open Set Function Polynomial

/-! ### 1. Subspace Realizations and Scalar Extension -/
namespace Submodule
variable {K : Type*} [Field K] {E E₁ E₂ : Type*}
/-- The matroid on `E` realized by coordinate functionals restricted to `L ≤ (E → K)`. -/
def realizedMatroid (L : Submodule K (E → K)) : Matroid E :=
  Matroid.vectorMatroid K (fun e ↦ (LinearMap.proj (R := K) e).comp L.subtype) Set.univ

/-- Definitional unfolding of `Submodule.realizedMatroid`. -/
lemma realizedMatroid_def (L : Submodule K (E → K)) :
    L.realizedMatroid =
      Matroid.vectorMatroid K (fun e ↦ (LinearMap.proj (R := K) e).comp L.subtype) Set.univ := rfl

/-- The ground set of `L.realizedMatroid` is `Set.univ`. -/
@[simp, grind =] theorem realizedMatroid_ground (L : Submodule K (E → K)) :
    L.realizedMatroid.E = Set.univ := rfl

/-- On a finite index type `E`, `L.realizedMatroid` is a finite matroid. -/
instance instFiniteRealizedMatroid [Finite E] (L : Submodule K (E → K)) :
    L.realizedMatroid.Finite := ⟨Set.finite_univ⟩

/-- Independence in `L.realizedMatroid` is `K`-linear independence of coordinate functionals. -/
@[simp, grind =] theorem realizedMatroid_indep_iff (L : Submodule K (E → K)) (I : Set E) :
    L.realizedMatroid.Indep I ↔
      LinearIndependent K (fun e : I ↦ (LinearMap.proj (R := K) (e : E)).comp L.subtype) := by
  rw [realizedMatroid_def, Matroid.vectorMatroid_indep_iff, and_iff_right (subset_univ I)]

/-- Every subspace-realized matroid `L.realizedMatroid` is `K`-representable. -/
theorem realizedMatroid_isRepresentableOver (L : Submodule K (E → K)) :
    L.realizedMatroid.IsRepresentableOver K := Matroid.vectorMatroid_isRepresentableOver K _ univ

/-- For a finite index type `E`, the rank of `L.realizedMatroid` equals `Module.finrank K L`. -/
theorem realizedMatroid_rank_eq_finrank [Finite E] (L : Submodule K (E → K)) :
    L.realizedMatroid.rank = Module.finrank K L := by
  let v : E → Module.Dual K L := fun e ↦ (LinearMap.proj (R := K) e).comp L.subtype
  have hcoann : (span K (v '' Set.univ)).dualCoannihilator = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    rw [mem_bot]; exact Subtype.ext <| funext fun e ↦
      (mem_dualCoannihilator x).mp hx (v e) (subset_span (mem_image_of_mem v (mem_univ e)))
  have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq (span K (v '' Set.univ))
  rw [hcoann, finrank_bot, add_zero] at hsum
  rw [realizedMatroid_def, Matroid.vectorMatroid_rank_eq_finrank K v Set.univ, hsum]

/-- `e` is a loop of `L.realizedMatroid` iff every vector in `L` vanishes at coordinate `e`. -/
theorem realizedMatroid_isLoop_iff (L : Submodule K (E → K)) (e : E) :
    L.realizedMatroid.IsLoop e ↔ ∀ x ∈ L, x e = 0 := by
  have hnot : ¬ L.realizedMatroid.Indep {e} ↔ L.realizedMatroid.IsLoop e := by
    rw [Matroid.indep_singleton, ← Matroid.not_isLoop_iff (mem_univ e), not_not]
  rw [← hnot, realizedMatroid_indep_iff, linearIndependent_unique_iff, not_ne_iff]
  exact ⟨fun h x hx ↦ congrArg (fun f : Module.Dual K L ↦ f ⟨x, hx⟩) h,
    fun h ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ h x hx⟩

/-- `L.realizedMatroid` is loopless iff every coordinate is nonzero on some `x ∈ L`. -/
theorem realizedMatroid_loopless_iff (L : Submodule K (E → K)) :
    L.realizedMatroid.Loopless ↔ ∀ e : E, ∃ x ∈ L, x e ≠ 0 := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  simp only [realizedMatroid_ground, mem_univ, true_implies, realizedMatroid_isLoop_iff, not_forall,
    exists_prop]

/-- Coordinate relabeling `e : E₁ ≃ E₂` induces a matroid isomorphism on `realizedMatroid`. -/
def realizedMatroidIsoOfCoordEquiv (L : Submodule K (E₁ → K)) (e : E₁ ≃ E₂) :
    L.realizedMatroid.Iso
      (L.map (LinearEquiv.funCongrLeft K K e.symm).toLinearMap).realizedMatroid := by
  let φ : (E₁ → K) ≃ₗ[K] (E₂ → K) := LinearEquiv.funCongrLeft K K e.symm
  let L' : Submodule K (E₂ → K) := L.map φ.toLinearMap
  let ψdual : Module.Dual K L' ≃ₗ[K] Module.Dual K L := (φ.submoduleMap L).dualMap
  let f : L.realizedMatroid.E ≃ L'.realizedMatroid.E := e.subtypeEquiv (fun _ ↦ by simp)
  refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
  rw [realizedMatroid_indep_iff, realizedMatroid_indep_iff]
  let g : (Subtype.val '' I : Set E₁) ≃ (Subtype.val '' (f '' I) : Set E₂) :=
    { toFun := fun x ↦ ⟨e x.val, by
        rcases x.property with ⟨w, hw, hwx⟩; exact ⟨f w, ⟨w, hw, rfl⟩, hwx ▸ rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        rcases y.property with ⟨_, ⟨w, hw, rfl⟩, hwy⟩
        exact ⟨w, hw, by rw [← hwy]; exact (e.symm_apply_apply w.val).symm⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  have hcomp :
      (fun x : (Subtype.val '' I : Set E₁) ↦ (LinearMap.proj (R := K) (x : E₁)).comp L.subtype) =
        ψdual.toLinearMap ∘
          (fun y : (Subtype.val '' (f '' I) : Set E₂) ↦
            (LinearMap.proj (R := K) (y : E₂)).comp L'.subtype) ∘ g :=
    funext fun x ↦ LinearMap.ext fun u ↦ by change u.val x.val = φ u.val (e x.val); simp [φ]
  rw [hcomp, LinearMap.linearIndependent_iff ψdual.toLinearMap
    (LinearMap.ker_eq_bot.mpr ψdual.injective), linearIndependent_equiv g]

/-- Evaluation of `realizedMatroidIsoOfCoordEquiv` on ground elements. -/
theorem realizedMatroidIsoOfCoordEquiv_apply (L : Submodule K (E₁ → K)) (e : E₁ ≃ E₂)
    (x : L.realizedMatroid.E) :
    ((realizedMatroidIsoOfCoordEquiv L e).toEquiv x : E₂) = e x.val := rfl
end Submodule

namespace Matroid
section ScalarExtension
variable {α : Type*} {M : Matroid α}
/-- A finite matroid `M` is representable over a field `K` iff it is isomorphic to
`L.realizedMatroid` for some subspace `L ≤ (Fin n → K)`. -/
theorem isRepresentableOver_iff_exists_isIso_realizedMatroid {K : Type*} [Field K] [M.Finite] :
    M.IsRepresentableOver K ↔
      ∃ (n : ℕ) (L : Submodule K (Fin n → K)), Nonempty (M.Iso L.realizedMatroid) := by
  constructor
  · intro hM
    obtain ⟨v, hMv⟩ := (isRepresentableOver_def K M).mp hM
    let E : Set α := M.E; have hMv' : M = vectorMatroid K v E := hMv
    let _ : _root_.Finite E := M.ground_finite; let n : ℕ := E.ncard
    let eqv : Fin n ≃ E := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq E)).symm
    let row : E → (Fin n → K) := fun x i ↦ v (eqv i).val x
    let L : Submodule K (Fin n → K) := Submodule.span K (Set.range row)
    let f : M.E ≃ L.realizedMatroid.E := eqv.symm.trans (Equiv.Set.univ (Fin n)).symm
    refine ⟨n, L, ⟨Iso.ofForallIndep f fun I ↦ ?_⟩⟩
    have hIE : (Subtype.val '' I : Set α) ⊆ E := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
    have hM_ind : M.Indep (Subtype.val '' I) = (vectorMatroid K v E).Indep (Subtype.val '' I) :=
      congrArg (fun N : Matroid α ↦ N.Indep (Subtype.val '' I)) hMv'
    rw [Submodule.realizedMatroid_indep_iff, hM_ind, vectorMatroid_indep_iff, and_iff_right hIE]
    let g : (Subtype.val '' (f '' I) : Set (Fin n)) ≃ (Subtype.val '' I : Set α) :=
      { toFun := fun i ↦ ⟨(eqv i.val).val, by
          rcases i.property with ⟨_, ⟨x, hxI, rfl⟩, hi⟩
          have hfx : eqv i.val = x := by rw [← hi]; exact eqv.apply_symm_apply x
          exact ⟨x, hxI, congrArg Subtype.val hfx.symm⟩⟩
        invFun := fun a ↦ ⟨eqv.symm ⟨a.val, hIE a.property⟩, by
          rcases a.property with ⟨x, hxI, hx⟩
          exact ⟨f x, ⟨x, hxI, rfl⟩, congrArg (fun u : E ↦ eqv.symm u) (Subtype.ext hx)⟩⟩
        left_inv := fun i ↦ Subtype.ext (by simp)
        right_inv := fun a ↦ Subtype.ext (by simp) }
    rw [← linearIndependent_equiv g]; simp only [linearIndependent_iff']
    refine ⟨fun h s c hsum i hi ↦ h s c ?_ i hi, fun h s c hsum i hi ↦ h s c ?_ i hi⟩
    · ext x
      have hx := congrArg (fun φ : Module.Dual K L ↦ φ ⟨row x, Submodule.subset_span ⟨x, rfl⟩⟩)
        hsum
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearMap.proj_apply, LinearMap.zero_apply, smul_eq_mul, row] at hx
      change (FunLike.evalLinearMap K _ x) (∑ j ∈ s, c j • v (g j).val) = 0
      rw [map_sum]; simp only [map_smul, FunLike.evalLinearMap_apply, smul_eq_mul]; exact hx
    · refine LinearMap.ext fun ⟨y, hy⟩ ↦ ?_
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearMap.proj_apply, LinearMap.zero_apply, smul_eq_mul]
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hu, hv, add_zero])
        (fun a u _ hu ↦ by
          have : ∑ j ∈ s, c j * (a * u j) = a * ∑ j ∈ s, c j * u j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          simp only [Pi.smul_apply, smul_eq_mul, this, hu, mul_zero]) hy
      rintro _ ⟨x, rfl⟩
      have hx := congrArg (FunLike.evalLinearMap K _ x) hsum
      rw [map_sum, map_zero] at hx
      simp only [map_smul, FunLike.evalLinearMap_apply, smul_eq_mul] at hx; exact hx
  · rintro ⟨_, L, ⟨e⟩⟩
    exact e.isRepresentableOver_iff.mpr L.realizedMatroid_isRepresentableOver

/-- Real-to-complex scalar extension: every `ℝ`-representable matroid is `ℂ`-representable. -/
theorem IsRepresentableOver.complex_of_real (hM : M.IsRepresentableOver ℝ) :
    M.IsRepresentableOver ℂ := by
  obtain ⟨v, hMv⟩ := (isRepresentableOver_def ℝ M).mp hM
  let vC : α → (M.E →₀ ℂ) := fun a ↦ (v a).mapRange Complex.ofReal Complex.ofReal_zero
  refine IsRepresentableOver.of_vectorMatroid (v := vC) (hMv.trans (ext_indep rfl fun I hIE ↦ ?_))
  rw [vectorMatroid_ground] at hIE
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  simp only [linearIndependent_iff']
  refine ⟨fun h s c hsum i hi ↦ ?_, fun h s c hsum i hi ↦ ?_⟩
  · have hproj (φ : ℂ →+ ℝ) (hφ : ∀ (z : ℂ) (r : ℝ), φ (z * (r : ℂ)) = φ z * r) :
        ∑ j ∈ s, φ (c j) • v j.val = 0 := by
      ext x
      have hx := congrArg (fun f : M.E →₀ ℂ ↦ φ (FunLike.evalLinearMap ℂ _ x f)) hsum
      rw [map_sum, map_sum, map_zero, map_zero] at hx
      change (FunLike.evalLinearMap ℝ _ x) (∑ j ∈ s, φ (c j) • v j.val) = 0; rw [map_sum]
      simpa [vC, map_smul, FunLike.evalLinearMap_apply, smul_eq_mul, hφ] using hx
    exact Complex.ext
      (h s (fun j ↦ (c j).re) (hproj Complex.reAddGroupHom fun z r ↦ by simp) i hi)
      (h s (fun j ↦ (c j).im) (hproj Complex.imAddGroupHom fun z r ↦ by simp) i hi)
  · have hsumC : ∑ j ∈ s, (c j : ℂ) • vC j.val = 0 := by
      ext x
      have hx :=
        congrArg (fun f : M.E →₀ ℝ ↦ Complex.ofRealHom (FunLike.evalLinearMap ℝ _ x f)) hsum
      rw [map_sum, map_sum, map_zero, map_zero] at hx
      change (FunLike.evalLinearMap ℂ _ x) (∑ j ∈ s, (c j : ℂ) • vC j.val) = 0; rw [map_sum]
      simpa [vC, map_smul, FunLike.evalLinearMap_apply, smul_eq_mul] using hx
    exact Complex.ofReal_eq_zero.mp (h s (fun j ↦ (c j : ℂ)) hsumC i hi)
end ScalarExtension

/-! ### 2. Combinatorial Invariants, Hoggar Binomial Shifts, and Positivity of `reducedCharCoeff` -/
section CombinatorialInvariants
variable {α β : Type*} {M N : Matroid α} {e : α}
/-- The `i`-th reduced Whitney count $w'_i(M) := [x^{r(M) - i}]\, T_M(x, 0)$ for $i \le r(M)$
(and $0$ for $i > r(M)$). -/
noncomputable def reducedWhitneyCount (M : Matroid α) (i : ℕ) : ℤ :=
  if i ≤ M.rank then
    (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).coeff (M.rank - i)
  else 0

/-- Unfolded definition of `Matroid.reducedWhitneyCount`. -/
lemma reducedWhitneyCount_def (M : Matroid α) (i : ℕ) :
    M.reducedWhitneyCount i = if i ≤ M.rank then
      (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).coeff (M.rank - i)
    else 0 := rfl

/-- Reduced Whitney counts vanish above the matroid rank. -/
@[simp] theorem reducedWhitneyCount_eq_zero_of_rank_lt (M : Matroid α) {i : ℕ} (hi : M.rank < i) :
    M.reducedWhitneyCount i = 0 := by rw [reducedWhitneyCount_def, ite_eq_right (by omega)]

/-- Isomorphic matroids have identical reduced Whitney counts. -/
theorem Iso.reducedWhitneyCount_eq {N : Matroid β} (f : M.Iso N) (i : ℕ) :
    M.reducedWhitneyCount i = N.reducedWhitneyCount i := by
  rw [reducedWhitneyCount_def, reducedWhitneyCount_def, f.tuttePoly_eq, f.rank_eq]

/-- If a finite matroid `M` contains a loop, every reduced Whitney count vanishes. -/
theorem reducedWhitneyCount_eq_zero_of_isLoop [M.Finite] (he : M.IsLoop e) (i : ℕ) :
    M.reducedWhitneyCount i = 0 := by
  rw [reducedWhitneyCount_def, he.tuttePoly_eq, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, coeff_zero, ite_self]

private lemma eval_aeval_eq (f : Fin 2 → Polynomial ℤ) (a : ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    (MvPolynomial.aeval f p).eval a = MvPolynomial.eval (fun i ↦ (f i).eval a) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp]

/-- For a nonempty finite matroid `M`, `M.reducedWhitneyCount i = 0` whenever `M.rank ≤ i`. -/
theorem reducedWhitneyCount_eq_zero_of_rank_le [M.Finite] [M.Nonempty] {i : ℕ}
    (hi : M.rank ≤ i) : M.reducedWhitneyCount i = 0 := by
  rcases hi.eq_or_lt with rfl | hlt
  · rw [reducedWhitneyCount_def, ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, eval_aeval_eq,
      show (fun j : Fin 2 ↦ (![Polynomial.X, (0 : Polynomial ℤ)] j).eval 0) = ![0, 0]
        by ext j; fin_cases j <;> simp, eval_zero_zero_tuttePoly_of_nonempty]
  · exact reducedWhitneyCount_eq_zero_of_rank_lt M hlt

/-- Coloop recurrence for `reducedWhitneyCount` on any finite matroid `M`. -/
theorem reducedWhitneyCount_of_isColoop [M.Finite] (he : M.IsColoop e) (i : ℕ) :
    M.reducedWhitneyCount i =
      if i ≤ (M ＼ {e}).rank then (M ＼ {e}).reducedWhitneyCount i else 0 := by
  rw [reducedWhitneyCount_def, he.tuttePoly_eq_deleteElem, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, ← he.deleteElem_rank_add_one_eq]
  by_cases hi : i ≤ (M ＼ {e}).rank
  · rw [ite_eq_left (by omega), ite_eq_left hi, reducedWhitneyCount_def, ite_eq_left hi,
      show (M ＼ {e}).rank + 1 - i = ((M ＼ {e}).rank - i) + 1 by omega, coeff_X_mul]
  · rw [ite_eq_right hi]; split_ifs
    · rw [show (M ＼ {e}).rank + 1 - i = 0 by omega, coeff_X_mul_zero]
    · rfl

/-- Strict-index coloop recurrence when `M ＼ {e}` is nonempty (e.g. `2 ≤ M.E.ncard`). -/
theorem reducedWhitneyCount_of_isColoop_of_nonempty [M.Finite] (he : M.IsColoop e)
    [(M ＼ {e}).Nonempty] (i : ℕ) :
    M.reducedWhitneyCount i =
      if i < (M ＼ {e}).rank then (M ＼ {e}).reducedWhitneyCount i else 0 := by
  rw [reducedWhitneyCount_of_isColoop he i]; split_ifs
  · rfl
  · exact reducedWhitneyCount_eq_zero_of_rank_le (by omega)
  · omega
  · rfl

/-- Tutte polynomial of a finite free (Boolean) matroid: $T_{B_E}(x, y) = x^{|E|}$. -/
theorem tuttePoly_freeOn {E : Set α} (hE : E.Finite) :
    (freeOn E).tuttePoly = (MvPolynomial.X (0 : Fin 2)) ^ E.ncard := by
  refine Set.Finite.induction_on (s := E) hE (by simp) fun {a s} ha hs ih ↦ ?_
  have : (freeOn (insert a s)).Finite := ⟨hs.insert a⟩
  have hcol : (freeOn (insert a s)).IsColoop a := by
    rw [← dual_isLoop_iff_isColoop, freeOn_dual_eq, loopyOn_isLoop_iff]; exact mem_insert a s
  rw [hcol.tuttePoly_eq_deleteElem, show (freeOn (insert a s)) ＼ {a} = freeOn s by
    rw [delete_eq_restrict, freeOn_ground, insert_sdiff_self_of_notMem ha,
      freeOn_restrict (subset_insert a s)], ih, ncard_insert_of_notMem ha hs, pow_succ']

/-- On any finite free matroid `freeOn E`, `reducedWhitneyCount i = if i = 0 then 1 else 0`. -/
theorem reducedWhitneyCount_freeOn {E : Set α} (hE : E.Finite) (i : ℕ) :
    (freeOn E).reducedWhitneyCount i = if i = 0 then 1 else 0 := by
  have hrk : (freeOn E).rank = E.ncard := by
    rw [← rk_ground, freeOn_ground, (freeOn_indep Subset.rfl).rk_eq_ncard]
  rw [reducedWhitneyCount_def, tuttePoly_freeOn hE, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, coeff_X_pow, hrk]
  by_cases hi : i = 0
  · subst hi; simp
  · rw [ite_eq_right hi]; split_ifs <;> omega

/-- For a finite loopless matroid `M`, `T_M(1, 0) = w^+_{r(M)}(M)`. -/
theorem eval_one_zero_tuttePoly_eq_unsignedWhitneyFirst_rank [M.Finite] [M.Loopless] :
    MvPolynomial.eval ![1, 0] M.tuttePoly = M.unsignedWhitneyFirst M.rank := by
  have h0 := congrArg (Polynomial.eval 0) M.charPoly_eq_aeval_tuttePoly
  rw [← Polynomial.coeff_zero_eq_eval_zero,
    show M.charPoly.coeff 0 = M.whitneyFirst M.rank by
      simpa using coeff_charPoly_sub_eq_whitneyFirst M le_rfl,
    eval_mul, eval_pow, eval_neg, eval_one, eval_aeval_eq,
    show (fun j : Fin 2 ↦ (![1 - Polynomial.X, (0 : Polynomial ℤ)] j).eval 0) = ![1, 0]
      by ext j; fin_cases j <;> simp] at h0
  rw [unsignedWhitneyFirst_def, h0, ← mul_assoc, ← pow_add,
    show M.rank + M.rank = 2 * M.rank by omega, pow_mul]; norm_num

private lemma coeff_one_aeval_X_zero (p : MvPolynomial (Fin 2) ℤ) :
    (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] p).coeff 1 =
      p.coeff (Finsupp.single 0 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_intCast]
    by_cases hd1 : d 1 = 0
    · rw [hd1, pow_zero, mul_one, ← C_eq_intCast, coeff_C_mul_X_pow]
      have hiff : Finsupp.single 0 1 = d ↔ 1 = d 0 :=
        ⟨fun h ↦ by simp [← h], fun h0 ↦ by ext i; fin_cases i <;> simp [← h0, hd1]⟩
      by_cases h0 : 1 = d 0
      · rw [ite_eq_left h0, ite_eq_left (hiff.mpr h0)]; simp
      · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 (hiff.mp h))]
    · rw [zero_pow hd1, mul_zero, mul_zero, coeff_zero,
        ite_eq_right (fun h ↦ hd1 (by simp [← h]))]
  | add p q hp hq => simp [map_add, hp, hq]

/-- For every finite matroid `M` with `1 ≤ M.rank`, `M.reducedWhitneyCount (M.rank - 1)` equals
Crapo's beta invariant `M.crapoBeta`. -/
theorem reducedWhitneyCount_rank_sub_one_eq_crapoBeta [M.Finite] (hr : 1 ≤ M.rank) :
    M.reducedWhitneyCount (M.rank - 1) = M.crapoBeta := by
  have : M.Nonempty := ⟨by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [← rk_ground, h, rk_empty] at hr; omega⟩
  rw [reducedWhitneyCount_def, ite_eq_left (Nat.sub_le _ _),
    show M.rank - (M.rank - 1) = 1 by omega, coeff_one_aeval_X_zero,
    coeff_X_zero_tuttePoly_eq_crapoBeta]

/-- The `i`-th independent-set `h`-vector entry $h_i(M) := [x^{r(M) - i}]\, T_M(x, 1)$ for
$i \le r(M)$ (and $0$ for $i > r(M)$). -/
noncomputable def indepHVector (M : Matroid α) (i : ℕ) : ℤ :=
  if i ≤ M.rank then
    (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly).coeff (M.rank - i)
  else 0

/-- Unfolded definition of `Matroid.indepHVector`. -/
lemma indepHVector_def (M : Matroid α) (i : ℕ) :
    M.indepHVector i = if i ≤ M.rank then
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly).coeff (M.rank - i)
    else 0 := rfl

/-- Independent-set `h`-vector entries vanish above the matroid rank. -/
@[simp] theorem indepHVector_eq_zero_of_rank_lt (M : Matroid α) {i : ℕ} (hi : M.rank < i) :
    M.indepHVector i = 0 := by rw [indepHVector_def, ite_eq_right (by omega)]

/-- Isomorphic matroids have identical independent-set `h`-vectors. -/
theorem Iso.indepHVector_eq {N : Matroid β} (f : M.Iso N) (i : ℕ) :
    M.indepHVector i = N.indepHVector i := by
  rw [indepHVector_def, indepHVector_def, f.tuttePoly_eq, f.rank_eq]

/-- The number $I_k(M)$ of `k`-element independent sets of `M`. -/
noncomputable def indepCount (M : Matroid α) (k : ℕ) : ℕ :=
  {I : Set α | M.Indep I ∧ I.ncard = k}.ncard

/-- Unfolded definition of `Matroid.indepCount`. -/
lemma indepCount_def (M : Matroid α) (k : ℕ) :
    M.indepCount k = {I : Set α | M.Indep I ∧ I.ncard = k}.ncard := rfl

/-- Isomorphic matroids have identical independent-set counts. -/
theorem Iso.indepCount_eq {N : Matroid β} (f : M.Iso N) (k : ℕ) :
    M.indepCount k = N.indepCount k :=
  BijOn.ncard_eq (f := f.image) ⟨fun I ⟨hI, hc⟩ ↦
    ⟨(f.indep_image_iff hI.subset_ground).mpr hI, (f.ncard_image hI.subset_ground).trans hc⟩,
    fun I₁ hI₁ I₂ hI₂ hEq ↦ by
      rw [← f.symm_image_image hI₁.1.subset_ground, hEq, f.symm_image_image hI₂.1.subset_ground],
    fun J ⟨hJ, hc⟩ ↦ ⟨f.symm.image J,
      ⟨(f.symm.indep_image_iff hJ.subset_ground).mpr hJ,
        (f.symm.ncard_image hJ.subset_ground).trans hc⟩, f.image_symm_image hJ.subset_ground⟩⟩

/-- For any rank-finite matroid `M`, `M.indepCount 0 = 1`. -/
@[simp] theorem indepCount_zero (M : Matroid α) [RankFinite M] : M.indepCount 0 = 1 := by
  rw [indepCount_def, show {I : Set α | M.Indep I ∧ I.ncard = 0} = {∅} by
    ext I; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hI, h0⟩ ↦ (ncard_eq_zero hI.finite).mp h0, fun h ↦ h ▸ ⟨M.empty_indep, by simp⟩⟩,
    ncard_singleton]

/-- For a finite matroid `M` and `k ≤ M.rank`, `M` has at least one `k`-element independent set. -/
theorem indepCount_pos_of_le_rank [M.Finite] {k : ℕ} (hk : k ≤ M.rank) : 0 < M.indepCount k := by
  obtain ⟨B, hB⟩ := M.exists_isBase; have hBfin : B.Finite := hB.finite
  obtain ⟨I, hIB, hIcard⟩ := Finset.exists_subset_card_eq (s := hBfin.toFinset) (n := k)
    (by rw [← ncard_eq_toFinset_card B hBfin, hB.ncard_eq_rank]; exact hk)
  rw [indepCount_def, ncard_pos (M.ground_finite.powerset.subset
    (t := {I | M.Indep I ∧ I.ncard = k}) fun _ h ↦ h.1.subset_ground)]
  exact ⟨(I : Set α), hB.indep.subset (hBfin.coe_toFinset ▸ Finset.coe_subset.mpr hIB),
    by rw [ncard_coe_finset, hIcard]⟩

private lemma tuttePoly_eq_finsum_powerset_local {γ : Type*} (N : Matroid γ) :
    N.tuttePoly = ∑ᶠ A ∈ 𝒫 N.E, ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ N.corank A *
      (MvPolynomial.X 1 - 1) ^ N.nullity A) :=
  N.tuttePoly_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ N.corank A *
      (MvPolynomial.X 1 - 1) ^ N.nullity A) (· ⊆ N.E)

private lemma natDegree_aeval_tuttePoly_le [M.Finite] (y : Polynomial ℤ) (hy : y.natDegree = 0) :
    (MvPolynomial.aeval ![Polynomial.X, y] M.tuttePoly).natDegree ≤ M.rank := by
  rw [tuttePoly_eq_finsum_powerset_local,
    finsum_mem_eq_finite_toFinset_sum _ M.ground_finite.powerset, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun A _ ↦ ?_
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : ((X - (1 : Polynomial ℤ)) ^ M.corank A).natDegree ≤ M.corank A :=
    natDegree_pow_le.trans <| by
      rw [show X - (1 : Polynomial ℤ) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
  have h2 : ((y - (1 : Polynomial ℤ)) ^ M.nullity A).natDegree = 0 :=
    Nat.eq_zero_of_le_zero <| natDegree_pow_le.trans <| by
      have := (natDegree_sub_le y (1 : Polynomial ℤ)).trans (max_le hy.le (by simp)); nlinarith
  exact natDegree_mul_le.trans (by rw [corank_def] at h1 ⊢; omega)

private lemma coeff_sum_C_mul_X_pow_sub (a : ℕ → ℤ) {r k : ℕ} (hk : k ≤ r) :
    (∑ j ∈ Finset.range (r + 1), C (a j) * X ^ (r - j)).coeff (r - k) = a k := by
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j hj hjk; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

private lemma coeff_comp_X_add_one {p : Polynomial ℤ} {r k : ℕ} (hdeg : p.natDegree ≤ r)
    (hk : k ≤ r) :
    (p.comp (X + 1)).coeff (r - k) =
      ∑ i ∈ Finset.range (k + 1), ((r - i).choose (k - i) : ℤ) * p.coeff (r - i) := by
  have hp : p = ∑ i ∈ Finset.range (r + 1), C (p.coeff (r - i)) * X ^ (r - i) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_bij (fun j _ ↦ r - j)
      (fun _ hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun _ h₁ _ h₂ h ↦ by simp only [Finset.mem_range] at h₁ h₂; omega)
      (fun i hi ↦ ⟨r - i, Finset.mem_range.mpr (by simp only [Finset.mem_range] at hi; omega),
        by simp only [Finset.mem_range] at hi; omega⟩)
      (fun _ hj ↦ by simp only [Finset.mem_range] at hj; rw [Nat.sub_sub_self (by omega)])
  conv_lhs => rw [hp]
  rw [sum_comp]; simp only [mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show (X + (1 : Polynomial ℤ)) ^ (r - i) = (1 + X) ^ (r - i) by rw [add_comm],
      add_pow, finsetSum_coeff, Finset.sum_eq_single (k - i)]
    · rw [one_pow, one_mul, show r - i - (k - i) = r - k by omega, ← C_eq_natCast,
        mul_comm (X ^ (r - k)), coeff_C_mul_X_pow, ite_eq_left rfl, mul_comm]
    · intro m hm hmk; have hmr : m ≤ r - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [one_pow, one_mul, ← C_eq_natCast, mul_comm (X ^ (r - i - m)), coeff_C_mul_X_pow,
        ite_eq_right (show r - k ≠ r - i - m by omega)]
    · exact fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim
  · intro i hi hnot
    simp only [Finset.mem_range] at hi hnot
    have hdeg_lt : ((X + (1 : Polynomial ℤ)) ^ (r - i)).natDegree < r - k :=
      lt_of_le_of_lt (natDegree_pow_le.trans <| by
        rw [show X + (1 : Polynomial ℤ) = X + C 1 by simp, natDegree_X_add_C, mul_one]) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]

/-- Composing a univariate specialization of `M.tuttePoly` with a polynomial `g` distributes over
`MvPolynomial.aeval`. -/
theorem aeval_tuttePoly_comp (M : Matroid α) (f : Fin 2 → Polynomial ℤ) (g : Polynomial ℤ) :
    (MvPolynomial.aeval f M.tuttePoly).comp g =
      MvPolynomial.aeval (fun i ↦ (f i).comp g) M.tuttePoly := by
  have hgen : ∀ p : MvPolynomial (Fin 2) ℤ,
      (MvPolynomial.aeval f p).comp g = MvPolynomial.aeval (fun i ↦ (f i).comp g) p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a => simp | add p q hp hq => simp [map_add, add_comp, hp, hq]
    | mul_X p i hp => simp [map_mul, mul_comp, hp]
  exact hgen M.tuttePoly

/-- **Hoggar Binomial-Shift Identity for Whitney Numbers**: for every finite loopless matroid `M`
and `k ≤ M.rank`, `M.unsignedWhitneyFirst k` is the binomial shift of `M.reducedWhitneyCount`. -/
theorem unsignedWhitneyFirst_eq_sum_reducedWhitneyCount [M.Finite] [M.Loopless] {k : ℕ}
    (hk : k ≤ M.rank) :
    M.unsignedWhitneyFirst k =
      ∑ i ∈ Finset.range (k + 1), ((M.rank - i).choose (k - i) : ℤ) * M.reducedWhitneyCount i := by
  have hcomp :
      (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).comp (X + 1) =
        ∑ j ∈ Finset.range (M.rank + 1), C (M.unsignedWhitneyFirst j) * X ^ (M.rank - j) := by
    have h1 := congrArg (fun q : Polynomial ℤ ↦ (-1 : Polynomial ℤ) ^ M.rank * q.comp (-X))
      M.charPoly_eq_aeval_tuttePoly
    rw [mul_comp, pow_comp, neg_comp, one_comp, ← mul_assoc, ← pow_add,
      show M.rank + M.rank = 2 * M.rank by omega, pow_mul, show (-1 : Polynomial ℤ) ^ 2 = 1 by ring,
      one_pow, one_mul, aeval_tuttePoly_comp] at h1
    rw [aeval_tuttePoly_comp,
      show (fun i : Fin 2 ↦ (![Polynomial.X, (0 : Polynomial ℤ)] i).comp (X + 1)) =
        (fun i : Fin 2 ↦ (![1 - Polynomial.X, (0 : Polynomial ℤ)] i).comp (-X)) by
          ext i; fin_cases i <;> simp [sub_comp, add_comm],
      ← h1, charPoly_eq_sum_whitneyFirst M, sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ M.rank := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [mul_comp, C_comp, pow_comp, X_comp, unsignedWhitneyFirst_def, map_mul, map_pow,
      map_neg, map_one]
    rw [show (-X : Polynomial ℤ) ^ (M.rank - j) = (-1 : Polynomial ℤ) ^ (M.rank - j) *
        X ^ (M.rank - j) by rw [show (-X : Polynomial ℤ) = (-1) * X by ring, mul_pow],
      show (-1 : Polynomial ℤ) ^ M.rank *
        (C (M.whitneyFirst j) * ((-1) ^ (M.rank - j) * X ^ (M.rank - j))) =
        (-1 : Polynomial ℤ) ^ (M.rank + (M.rank - j)) * C (M.whitneyFirst j) * X ^ (M.rank - j)
        by rw [pow_add]; ring,
      show M.rank + (M.rank - j) = j + 2 * (M.rank - j) by omega, pow_add, pow_mul]; simp
  have hshift := coeff_comp_X_add_one
    (natDegree_aeval_tuttePoly_le (M := M) (0 : Polynomial ℤ) natDegree_zero) hk
  rw [hcomp, coeff_sum_C_mul_X_pow_sub _ hk] at hshift
  rw [hshift]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ M.rank := by have := Finset.mem_range.mp hi; omega
  rw [reducedWhitneyCount_def, ite_eq_left hir]

/-- **Hoggar Binomial-Shift Identity for Independent Sets**: for every finite matroid `M` and
`k ≤ M.rank`, `(M.indepCount k : ℤ)` is the binomial shift of `M.indepHVector`. -/
theorem indepCount_eq_sum_indepHVector [M.Finite] {k : ℕ} (hk : k ≤ M.rank) :
    (M.indepCount k : ℤ) =
      ∑ i ∈ Finset.range (k + 1), ((M.rank - i).choose (k - i) : ℤ) * M.indepHVector i := by
  classical
  have hcomp :
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly).comp (X + 1) =
        ∑ j ∈ Finset.range (M.rank + 1), C (M.indepCount j : ℤ) * X ^ (M.rank - j) := by
    rw [aeval_tuttePoly_comp,
      show (fun i : Fin 2 ↦ (![Polynomial.X, (1 : Polynomial ℤ)] i).comp (X + 1)) =
        ![Polynomial.X + 1, 1] by ext i; fin_cases i <;> simp,
      tuttePoly_eq_finsum_powerset_local,
      finsum_mem_eq_finite_toFinset_sum _ M.ground_finite.powerset, map_sum]
    have hfinI : {I : Set α | M.Indep I}.Finite :=
      M.ground_finite.powerset.subset fun _ hI ↦ hI.subset_ground
    have hsumI : ∑ A ∈ M.ground_finite.powerset.toFinset,
        (MvPolynomial.aeval ![Polynomial.X + 1, (1 : Polynomial ℤ)])
          ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ M.corank A *
            (MvPolynomial.X 1 - 1) ^ M.nullity A) =
        ∑ I ∈ hfinI.toFinset, (X : Polynomial ℤ) ^ (M.rank - I.ncard) := by
      rw [← Finset.sum_subset (fun I hI ↦ M.ground_finite.powerset.mem_toFinset.mpr
          (hfinI.mem_toFinset.mp hI).subset_ground)]
      · refine Finset.sum_congr rfl fun I hI ↦ ?_
        have hInd : M.Indep I := hfinI.mem_toFinset.mp hI
        have hnull := (M.nullity_eq_zero_iff_indep hInd.subset_ground hInd.finite).mpr hInd
        simp [hnull, corank_def, hInd.rk_eq_ncard]
      · intro A hA hnot
        have hAE : A ⊆ M.E := M.ground_finite.powerset.mem_toFinset.mp hA
        have hnull : M.nullity A ≠ 0 :=
          mt (M.nullity_eq_zero_iff_indep hAE (M.set_finite A hAE)).mp
            fun hI ↦ hnot (hfinI.mem_toFinset.mpr hI)
        simp [zero_pow hnull]
    have hmaps : ∀ I ∈ hfinI.toFinset, I.ncard ∈ Finset.range (M.rank + 1) := fun I hI ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((hfinI.mem_toFinset.mp hI).rk_eq_ncard ▸ M.rk_le_rank I))
    rw [hsumI, ← Finset.sum_fiberwise_of_maps_to (g := Set.ncard)
      (f := fun I ↦ (X : Polynomial ℤ) ^ (M.rank - I.ncard)) hmaps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfinJ : {I : Set α | M.Indep I ∧ I.ncard = j}.Finite := hfinI.subset fun _ h ↦ h.1
    rw [Finset.sum_congr rfl (g := fun _ ↦ (X : Polynomial ℤ) ^ (M.rank - j))
        (fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]),
      Finset.sum_const, nsmul_eq_mul, indepCount_def, ncard_eq_toFinset_card _ hfinJ,
      show hfinI.toFinset.filter (fun I ↦ I.ncard = j) = hfinJ.toFinset by ext I; simp,
      C_eq_natCast]
  have hshift := coeff_comp_X_add_one
    (natDegree_aeval_tuttePoly_le (M := M) (1 : Polynomial ℤ) natDegree_one) hk
  rw [hcomp, coeff_sum_C_mul_X_pow_sub _ hk] at hshift
  rw [hshift]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ M.rank := by have := Finset.mem_range.mp hi; omega
  rw [indepHVector_def, ite_eq_left hir]

private lemma reducedCharCoeff_eq_zero_of_not_loopless [M.Finite] (hL : ¬ M.Loopless) (k : ℕ) :
    M.reducedCharCoeff k = 0 := by
  rw [loopless_iff_forall_not_isLoop] at hL; push Not at hL
  obtain ⟨_, _, hf⟩ := hL
  rw [reducedCharCoeff_def, reducedCharPoly_def, hf.charPoly_eq_zero, zero_divByMonic, coeff_zero,
    mul_zero]

/-- **standard Lean axioms Strict Positivity of `reducedCharCoeff`**: for every finite loopless
matroid `M`
of rank `d + 1` and `k ≤ d`, `0 < M.reducedCharCoeff k` (by deletion-contraction induction). -/
theorem reducedCharCoeff_pos (M : Matroid α) [M.Finite] [M.Loopless] {d k : ℕ}
    (hd : M.rank = d + 1) (hk : k ≤ d) : 0 < M.reducedCharCoeff k := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite] [M.Loopless] {d k : ℕ},
      M.E.ncard ≤ n → M.rank = d + 1 → k ≤ d → 0 < M.reducedCharCoeff k from
    this M.E.ncard M le_rfl hd hk
  intro n; induction n with
  | zero =>
    intro M _ _ d k hn hd _
    rw [← rk_ground, (ncard_eq_zero M.ground_finite).mp (by omega), rk_empty] at hd; omega
  | succ m ih =>
    intro M _ _ d k hn hd hk
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · rw [reducedCharCoeff_zero M (by omega)]; exact zero_lt_one
    obtain ⟨e, he⟩ : M.E.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [← rk_ground, h, rk_empty] at hd; omega
    have hX1_ne : (X - (1 : Polynomial ℤ)) ≠ 0 := fun h ↦ by
      have := congrArg (·.coeff 1) h; simp [coeff_one] at this
    have : (M ＼ {e}).Loopless := loopless_iff_forall_not_isLoop.mpr fun x _ hx ↦ by
      have hxl := (delete_isLoop_iff.mp hx).1
      exact loopless_iff_forall_not_isLoop.mp ‹M.Loopless› x hxl.mem_ground hxl
    by_cases hcol : M.IsColoop e
    · have hred_eq : M.reducedCharPoly = (M ＼ {e}).charPoly := by
        have h1 := charPoly_eq_X_sub_one_mul_reducedCharPoly M (by omega)
        rw [hcol.charPoly_eq,
          contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr hcol)] at h1
        exact (mul_right_inj' hX1_ne).mp h1.symm
      have hrk_del : (M ＼ {e}).rank = d := by have := hcol.deleteElem_rank_add_one_eq; omega
      rw [reducedCharCoeff_of_rank_eq_succ hd, hred_eq, ← hrk_del,
        coeff_charPoly_sub_eq_whitneyFirst (M ＼ {e}) (hrk_del.symm ▸ hk),
        ← unsignedWhitneyFirst_def]
      exact unsignedWhitneyFirst_pos (M ＼ {e}) (hrk_del.symm ▸ hk)
    · have hnl : ¬ M.IsLoop e := loopless_iff_forall_not_isLoop.mp ‹M.Loopless› e he
      have hrk_del : (M ＼ {e}).rank = d + 1 := by rw [deleteElem_rank_eq_of_not_isColoop hcol, hd]
      have hrk_con : (M ／ {e}).rank = d := by
        have := (isNonloop_of_not_isLoop he hnl).contractElem_rank_add_one_eq; omega
      have hred_sub : M.reducedCharPoly =
          (M ＼ {e}).reducedCharPoly - (M ／ {e}).reducedCharPoly := by
        have h1 := charPoly_eq_sub_of_not_isLoop_of_not_isColoop he hnl hcol
        rw [charPoly_eq_X_sub_one_mul_reducedCharPoly M (by omega),
          charPoly_eq_X_sub_one_mul_reducedCharPoly (M ＼ {e}) (by omega),
          charPoly_eq_X_sub_one_mul_reducedCharPoly (M ／ {e}) (by omega), ← mul_sub] at h1
        exact (mul_right_inj' hX1_ne).mp h1
      have hcoeff_add : M.reducedCharCoeff k =
          (M ＼ {e}).reducedCharCoeff k + (M ／ {e}).reducedCharCoeff (k - 1) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
        rw [reducedCharCoeff_of_rank_eq_succ hd, reducedCharCoeff_of_rank_eq_succ hrk_del,
          reducedCharCoeff_of_rank_eq_succ (d := d - 1) (by omega), Nat.add_sub_cancel,
          show d - 1 - j = d - (j + 1) by omega, hred_sub, coeff_sub, pow_succ]; ring
      have hcard_lt : (M.E \ {e}).ncard ≤ m := by
        have := ncard_sdiff_singleton_add_one he M.ground_finite; omega
      have hpos_del := ih (M ＼ {e}) (by rw [delete_ground]; exact hcard_lt) hrk_del hk
      have hnn_con : 0 ≤ (M ／ {e}).reducedCharCoeff (k - 1) := by
        by_cases hL : (M ／ {e}).Loopless
        · exact (ih (M ／ {e}) (by rw [contract_ground]; exact hcard_lt)
            (d := d - 1) (by omega) (by omega)).le
        · rw [reducedCharCoeff_eq_zero_of_not_loopless hL]
      omega

/-- Nonnegativity of `M.reducedCharCoeff k` for every finite matroid `M` and `k < M.rank`. -/
theorem reducedCharCoeff_nonneg (M : Matroid α) [M.Finite] {k : ℕ} (hk : k < M.rank) :
    0 ≤ M.reducedCharCoeff k := by
  by_cases hL : M.Loopless
  · exact (reducedCharCoeff_pos M (d := M.rank - 1) (by omega) (by omega)).le
  · rw [reducedCharCoeff_eq_zero_of_not_loopless hL]

/-- Absence of internal zeros in `(μ^0(M), …, μ^{r(M)-1}(M))` for every finite matroid `M`. -/
theorem hasNoInternalZerosFin_reducedCharCoeff (M : Matroid α) [M.Finite] :
    HasNoInternalZerosFin (fun i : Fin M.rank ↦ M.reducedCharCoeff i.val) := by
  by_cases hL : M.Loopless
  · exact hasNoInternalZerosFin_of_pos fun i ↦
      reducedCharCoeff_pos M (d := M.rank - 1) (by have := i.isLt; omega) (by have := i.isLt; omega)
  · intro i _ _ _ _ hi _; dsimp only at hi
    rw [reducedCharCoeff_eq_zero_of_not_loopless hL] at hi; exact absurd hi (lt_irrefl 0)
end CombinatorialInvariants

/-! ### 3. Free Extension, Free Coextension, and Brylawski's Identity -/
section FreeExtensionAndCoextension
variable {α : Type*} {M : Matroid α}
private def freeExtendBaseMatroid (M : Matroid α) : Matroid (Option α) :=
  (M.map Option.some (Option.some_injective α).injOn).disjointSum (freeOn {none})
    (by rw [map_ground, freeOn_ground]; simp)

private lemma freeExtendBaseMatroid_ground (M : Matroid α) :
    (freeExtendBaseMatroid M).E = insert none (Option.some '' M.E) := by
  rw [freeExtendBaseMatroid, disjointSum_ground_eq, map_ground, freeOn_ground, union_singleton]

private lemma freeExtendBaseMatroid_indep_iff (M : Matroid α) {I : Set (Option α)} :
    (freeExtendBaseMatroid M).Indep I ↔
      I ⊆ insert none (Option.some '' M.E) ∧ M.Indep (Option.some ⁻¹' I) := by
  rw [freeExtendBaseMatroid, disjointSum_indep_iff, map_indep_iff, map_ground, freeOn_ground,
    freeOn_indep_iff, union_singleton]
  refine ⟨?_, fun ⟨hIE, hInd⟩ ↦ ⟨⟨Option.some ⁻¹' I, hInd, ?_⟩, inter_subset_right, hIE⟩⟩
  · rintro ⟨⟨J, hJ, hIJ⟩, _, hIE⟩; refine ⟨hIE, ?_⟩
    have hpre : Option.some ⁻¹' I = J := by
      ext a
      have ha : Option.some a ∈ I ∩ Option.some '' M.E ↔ Option.some a ∈ Option.some '' J := by
        rw [hIJ]
      simp only [mem_inter_iff, mem_image, Option.some.injEq, exists_eq_right, mem_preimage] at ha ⊢
      exact ⟨fun haI ↦ ha.mp ⟨haI, by
        rcases hIE haI with h0 | ⟨b, hbE, hb⟩
        · cases h0
        · cases hb; exact hbE⟩,
        fun haJ ↦ (ha.mpr haJ).1⟩
    rwa [hpre]
  · ext (rfl | a)
    · simp
    · simp only [mem_inter_iff, mem_image, Option.some.injEq, mem_preimage, exists_eq_right]
      exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, hInd.subset_ground ha⟩⟩

private lemma freeExtend_card_aug {I J : Set (Option α)}
    (hI : I ⊆ insert none (Option.some '' M.E) ∧ M.Indep (Option.some ⁻¹' I) ∧ I.encard ≤ M.eRank)
    (hJ : J ⊆ insert none (Option.some '' M.E) ∧ M.Indep (Option.some ⁻¹' J) ∧ J.encard ≤ M.eRank)
    (hfin : I.Finite) (hJfin : J.Finite) (hcard : I.encard < J.encard) :
    ∃ e ∈ J, e ∉ I ∧ insert e I ⊆ insert none (Option.some '' M.E) ∧
      M.Indep (Option.some ⁻¹' insert e I) ∧ (insert e I).encard ≤ M.eRank := by
  have hins_le (e : Option α) (heI : e ∉ I) : (insert e I).encard ≤ M.eRank := by
    rw [encard_insert_of_notMem heI]
    exact ((ENat.add_one_le_iff (encard_ne_top_iff.mpr hfin)).mpr hcard).trans hJ.2.2
  by_cases h0 : none ∈ J ∧ none ∉ I
  · exact ⟨none, h0.1, h0.2, insert_subset (mem_insert none _) hI.1,
      (show Option.some ⁻¹' insert none I = Option.some ⁻¹' I by ext; simp) ▸ hI.2.1,
      hins_le none h0.2⟩
  have hpre_lt : (Option.some ⁻¹' I).encard < (Option.some ⁻¹' J).encard := by
    have hcard_ins {S : Set (Option α)} (hS : S.Finite) (hn : none ∈ S) :
        S.encard = ((Option.some ⁻¹' S).ncard + 1 : ℕ) := by
      have hSeq : S = insert none (Option.some '' (Option.some ⁻¹' S)) := by
        ext (rfl | a) <;> simp [hn]
      conv_lhs => rw [hSeq]
      rw [encard_insert_of_notMem (by simp), (Option.some_injective α).encard_image,
        ← (hS.preimage (Option.some_injective α).injOn).cast_ncard_eq]; rfl
    by_cases hnoneJ : none ∈ J
    · have hnoneI : none ∈ I := by tauto
      rw [hcard_ins hfin hnoneI, hcard_ins hJfin hnoneJ, Nat.cast_lt] at hcard
      rw [← (hfin.preimage (Option.some_injective α).injOn).cast_ncard_eq,
        ← (hJfin.preimage (Option.some_injective α).injOn).cast_ncard_eq, Nat.cast_lt]; omega
    · have hJeq : J = Option.some '' (Option.some ⁻¹' J) := by ext (rfl | a) <;> simp [hnoneJ]
      calc (Option.some ⁻¹' I).encard ≤ I.encard := by
            rw [← (Option.some_injective α).encard_image]
            exact encard_le_encard (image_preimage_subset Option.some I)
        _ < J.encard := hcard
        _ = (Option.some ⁻¹' J).encard := by
            conv_lhs => rw [hJeq]; exact (Option.some_injective α).encard_image _
  obtain ⟨a, ⟨haJ, haI⟩, haug⟩ := hI.2.1.augment hJ.2.1 hpre_lt
  exact ⟨some a, haJ, haI, insert_subset (hJ.1 haJ) hI.1,
    (show Option.some ⁻¹' insert (some a) I = insert a (Option.some ⁻¹' I) by ext; simp) ▸ haug,
    hins_le _ haI⟩

/-- The single-element free extension `M + e` (with new element `none : Option α`) of `M`. -/
def freeExtend (M : Matroid α) : Matroid (Option α) :=
  let E' : Set (Option α) := insert none (Option.some '' M.E)
  let Ind : Set (Option α) → Prop :=
    fun I ↦ I ⊆ E' ∧ M.Indep (Option.some ⁻¹' I) ∧ I.encard ≤ M.eRank
  have hsub : ∀ I J, Ind J → I ⊆ J → Ind I := fun _ _ hJ hIJ ↦
    ⟨hIJ.trans hJ.1, hJ.2.1.subset (preimage_mono hIJ), (encard_le_encard hIJ).trans hJ.2.2⟩
  IndepMatroid.matroid
    { E := E', Indep := Ind, indep_empty := ⟨empty_subset _, by simp, by simp⟩, indep_subset := hsub
      indep_aug := by
        by_cases htop : M.eRank = ⊤
        · rw [show Ind = (freeExtendBaseMatroid M).Indep by
            ext I; simp [Ind, E', freeExtendBaseMatroid_indep_iff, htop]]
          exact fun _ _ hI hImax hBmax ↦ Indep.exists_insert_of_not_maximal _ hI hImax hBmax
        · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
          exact (IndepMatroid.ofBddAugment E' Ind ⟨empty_subset _, by simp, by simp⟩ hsub
            (fun I J hI hJ hlt ↦ freeExtend_card_aug hI hJ
              (finite_of_encard_le_coe (hr ▸ hI.2.2)) (finite_of_encard_le_coe (hr ▸ hJ.2.2)) hlt)
            ⟨r, fun _ hI ↦ hr ▸ hI.2.2⟩ (fun _ hI ↦ hI.1)).indep_aug
      indep_maximal := by
        by_cases htop : M.eRank = ⊤
        · intro X hXE; rw [show Ind = (freeExtendBaseMatroid M).Indep by
            ext I; simp [Ind, E', freeExtendBaseMatroid_indep_iff, htop]]
          exact (freeExtendBaseMatroid M).maximality X (freeExtendBaseMatroid_ground M ▸ hXE)
        · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
          exact fun X _ ↦ Matroid.existsMaximalSubsetProperty_of_bdd ⟨r, fun _ hI ↦ hr ▸ hI.2.2⟩ X
      subset_ground := fun _ hI ↦ hI.1 }

/-- The ground set of `M.freeExtend` is `insert none (Option.some '' M.E)`. -/
@[simp, grind =] theorem freeExtend_ground (M : Matroid α) :
    M.freeExtend.E = insert none (Option.some '' M.E) := rfl

/-- Characterization of independence in `M.freeExtend`. -/
@[simp, grind =] theorem freeExtend_indep_iff (M : Matroid α) (I : Set (Option α)) :
    M.freeExtend.Indep I ↔
      I ⊆ insert none (Option.some '' M.E) ∧ M.Indep (Option.some ⁻¹' I) ∧ I.encard ≤ M.eRank :=
  Iff.rfl

/-- The free extension of a finite matroid is finite. -/
instance freeExtend_finite (M : Matroid α) [M.Finite] : M.freeExtend.Finite :=
  ⟨(M.ground_finite.image Option.some).insert none⟩

private lemma freeExtend_isBase_of_indep [RankFinite M] {B : Set (Option α)}
    (hB : M.freeExtend.Indep B) (hc : B.encard = M.eRank) : M.freeExtend.IsBase B := by
  refine isBase_iff_maximal_indep.mpr ⟨hB, fun I hI hBI ↦ ?_⟩
  have hIfin : I.Finite := finite_of_encard_le_coe (M.cast_rank_eq ▸ hI.2.2)
  have hBfin : B.Finite := hIfin.subset hBI
  have h3 : I.encard = M.eRank := le_antisymm hI.2.2 (hc ▸ encard_le_encard hBI)
  rw [← hIfin.cast_ncard_eq, ← M.cast_rank_eq, Nat.cast_inj] at h3
  rw [← hBfin.cast_ncard_eq, ← M.cast_rank_eq, Nat.cast_inj] at hc
  exact (eq_of_subset_of_ncard_le hBI (by omega) hIfin).ge

private lemma freeExtend_isBase_of_isBase [RankFinite M] {B : Set α} (hB : M.IsBase B) :
    M.freeExtend.IsBase (Option.some '' B) := by
  have hc : (Option.some '' B).encard = M.eRank := by
    rw [(Option.some_injective α).encard_image, hB.encard_eq_eRank]
  exact freeExtend_isBase_of_indep ⟨(image_mono hB.subset_ground).trans (subset_insert none _),
    by simpa [preimage_image_eq _ (Option.some_injective α)] using hB.indep, hc.le⟩ hc

/-- The single-element free extension preserves matroid rank (`M.freeExtend.rank = M.rank`). -/
theorem freeExtend_rank (M : Matroid α) [RankFinite M] : M.freeExtend.rank = M.rank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  rw [← (freeExtend_isBase_of_isBase hB).ncard_eq_rank, ← hB.ncard_eq_rank,
    ncard_image_of_injective B (Option.some_injective α)]

/-- The Lenz–Brylawski single-element free coextension `M × e := (M✶.freeExtend)✶`. -/
def freeCoextend (M : Matroid α) : Matroid (Option α) := M✶.freeExtend✶

/-- Definitional unfolding of `Matroid.freeCoextend`. -/
lemma freeCoextend_def (M : Matroid α) : M.freeCoextend = M✶.freeExtend✶ := rfl

/-- The ground set of `M.freeCoextend` is `insert none (Option.some '' M.E)`. -/
@[simp, grind =] theorem freeCoextend_ground (M : Matroid α) :
    M.freeCoextend.E = insert none (Option.some '' M.E) := rfl

/-- The free coextension of a finite matroid is finite. -/
instance freeCoextend_finite (M : Matroid α) [M.Finite] : M.freeCoextend.Finite :=
  ⟨(M.ground_finite.image Option.some).insert none⟩

/-- Every free coextension has nonempty ground set (containing `none`). -/
instance freeCoextend_nonempty (M : Matroid α) : M.freeCoextend.Nonempty := ⟨⟨none, mem_insert _ _⟩⟩

/-- For every finite matroid `M`, `M.freeCoextend.rank = M.rank + 1`. -/
theorem freeCoextend_rank (M : Matroid α) [M.Finite] : M.freeCoextend.rank = M.rank + 1 := by
  have := M✶.freeExtend.rank_add_dual_rank; have := M.rank_add_dual_rank
  have := freeExtend_rank M✶
  have : M✶.freeExtend.E.ncard = M.E.ncard + 1 := by
    rw [freeExtend_ground, dual_ground, ncard_insert_of_notMem (by simp)
      (M.ground_finite.image Option.some), ncard_image_of_injective _ (Option.some_injective α)]
  rw [freeCoextend_def]; omega

/-- For every finite matroid `M` (even with loops), `M.freeCoextend` is loopless. -/
theorem freeCoextend_loopless (M : Matroid α) [M.Finite] : M.freeCoextend.Loopless := by
  rw [loopless_iff_forall_not_isLoop]; intro x _ hloop
  rw [freeCoextend_def, dual_isLoop_iff_isColoop, isColoop_iff_forall_mem_isBase] at hloop
  obtain ⟨B, hB⟩ := M✶.exists_isBase
  have hBext : M✶.freeExtend.IsBase (Option.some '' B) := freeExtend_isBase_of_isBase hB
  rcases x with _ | a
  · exact (by simp : (none : Option α) ∉ Option.some '' B) (hloop hBext)
  · by_cases haB : a ∈ B
    · let B' : Set (Option α) := insert none (Option.some '' (B \ {a}))
      have hB'enc : B'.encard = M✶.eRank := by
        rw [← ((hB.finite.sdiff.image Option.some).insert none).cast_ncard_eq,
          ncard_insert_of_notMem (by simp) (hB.finite.sdiff.image Option.some),
          ncard_image_of_injective _ (Option.some_injective α),
          ncard_sdiff_singleton_add_one haB hB.finite, hB.ncard_eq_rank, M✶.cast_rank_eq]
      have hB'base : M✶.freeExtend.IsBase B' := freeExtend_isBase_of_indep
        ⟨insert_subset (mem_insert none _)
            ((image_mono (sdiff_subset.trans hB.subset_ground)).trans (subset_insert none _)),
          (show Option.some ⁻¹' B' = B \ {a} by ext; simp [B']) ▸ hB.indep.subset sdiff_subset,
          hB'enc.le⟩ hB'enc
      exact (by simp [B'] : some a ∉ B') (hloop hB'base)
    · exact (by simp [haB] : some a ∉ Option.some '' B) (hloop hBext)

private lemma freeExtend_rk_image_some {S : Set α} (hS : S ⊆ M.E) :
    M.freeExtend.rk (Option.some '' S) = M.rk S := by
  obtain ⟨I, hI⟩ := M.exists_isBasis S
  have hIext : M.freeExtend.IsBasis (Option.some '' I) (Option.some '' S) := by
    rw [isBasis_iff_maximal ((image_mono hS).trans (subset_insert none _))]
    refine ⟨⟨⟨(image_mono hI.indep.subset_ground).trans (subset_insert none _),
      by simpa [preimage_image_eq _ (Option.some_injective α)] using hI.indep,
      by rw [(Option.some_injective α).encard_image, ← hI.indep.eRk_eq_encard]
         exact M.eRk_le_eRank I⟩,
      image_mono hI.subset⟩, fun J ⟨hJind, hJS⟩ hIJ ↦ ?_⟩
    have hJeq : J = Option.some '' (Option.some ⁻¹' J) := by
      ext (rfl | a)
      · exact ⟨fun h ↦ (by simpa using hJS h : False).elim, by simp⟩
      · simp
    rw [hJeq, ← hI.eq_of_subset_indep hJind.2.1 (fun a ha ↦ hIJ (mem_image_of_mem Option.some ha))
      (fun a ha ↦ by rcases hJS ha with ⟨_, hbS, hb⟩; cases hb; exact hbS)]
  rw [hIext.rk_eq_ncard, hI.rk_eq_ncard, ncard_image_of_injective _ (Option.some_injective α)]

private lemma freeExtend_rk_insert_none [M.Finite] {S : Set α} (hS : S ⊆ M.E) :
    M.freeExtend.rk (insert none (Option.some '' S)) = min (M.rk S + 1) M.rank := by
  have hrk_some := freeExtend_rk_image_some hS
  refine le_antisymm (le_min
    ((M.freeExtend.rk_insert_le (M.freeExtend.isRkFinite_set _) none).trans (by omega))
    ((M.freeExtend.rk_le_rank _).trans_eq (freeExtend_rank M))) ?_
  by_cases hlt : M.rk S < M.rank
  · obtain ⟨I, hI⟩ := M.exists_isBasis S; have hIfin := hI.indep.finite
    have hind : M.freeExtend.Indep (insert none (Option.some '' I)) := by
      refine ⟨insert_subset (mem_insert none _)
          ((image_mono hI.indep.subset_ground).trans (subset_insert none _)),
        (show I = Option.some ⁻¹' insert none (Option.some '' I) by ext; simp) ▸ hI.indep, ?_⟩
      rw [encard_insert_of_notMem (by simp), (Option.some_injective α).encard_image,
        ← hIfin.cast_ncard_eq, ← M.cast_rank_eq, ← hI.rk_eq_ncard]
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hle := M.freeExtend.rk_mono
      (insert_subset_insert (a := none) (image_mono (f := Option.some) hI.subset))
    rw [hind.rk_eq_ncard, ncard_insert_of_notMem (by simp) (hIfin.image Option.some),
      ncard_image_of_injective _ (Option.some_injective α), ← hI.rk_eq_ncard] at hle
    exact (min_le_left _ _).trans hle
  · have hmono := M.freeExtend.rk_mono (subset_insert none (Option.some '' S))
    rw [hrk_some] at hmono; exact (min_le_right _ _).trans ((Nat.le_of_not_lt hlt).trans hmono)

private lemma aeval_zero_X_freeExtend_tuttePoly [M.Finite] :
    MvPolynomial.aeval ![(0 : Polynomial ℤ), Polynomial.X] M.freeExtend.tuttePoly =
      Polynomial.X * MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] M.tuttePoly := by
  rw [tuttePoly_eq_finsum_powerset_local M.freeExtend, tuttePoly_eq_finsum_powerset_local M,
    finsum_mem_eq_finite_toFinset_sum _ M.freeExtend.ground_finite.powerset,
    finsum_mem_eq_finite_toFinset_sum _ M.ground_finite.powerset, map_sum, map_sum, Finset.mul_sum,
    ← finsum_mem_eq_finite_toFinset_sum _ M.freeExtend.ground_finite.powerset,
    ← finsum_mem_eq_finite_toFinset_sum _ M.ground_finite.powerset,
    finsum_mem_powerset_sdiff_elem M.freeExtend.ground_finite (mem_insert none _),
    ← finsum_mem_add_distrib M.freeExtend.ground_finite.sdiff.powerset,
    show M.freeExtend.E \ {none} = Option.some '' M.E by
      rw [freeExtend_ground, insert_sdiff_self_of_notMem (by simp)]]
  refine (finsum_mem_eq_of_bijOn (fun S : Set α ↦ Option.some '' S)
    ⟨fun _ hS ↦ image_mono hS, fun _ _ _ _ h ↦ (Option.some_injective α).image_injective h,
      fun A hA ↦ ⟨Option.some ⁻¹' A,
        fun a ha ↦ by rcases hA ha with ⟨b, hbE, hb⟩; cases hb; exact hbE,
        Set.ext fun x ↦ by
          rcases x with _ | a
          · exact ⟨by simp, fun h ↦ (by simpa using hA h : False).elim⟩
          · simp⟩⟩ fun S hS ↦ ?_).symm
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub, sub_self]
  have hSfin : S.Finite := M.set_finite S hS
  have hA0_sub : Option.some '' S ⊆ M.freeExtend.E := (image_mono hS).trans (subset_insert none _)
  have hc0 : M.freeExtend.corank (Option.some '' S) = M.corank S := by
    rw [corank_def, corank_def, freeExtend_rank, freeExtend_rk_image_some hS]
  have hn0 : M.freeExtend.nullity (Option.some '' S) = M.nullity S := by
    rw [nullity_def, nullity_def, inter_eq_self_of_subset_left hA0_sub,
      inter_eq_self_of_subset_left hS, ncard_image_of_injective _ (Option.some_injective α),
      freeExtend_rk_image_some hS]
  have hn1_eq : M.freeExtend.nullity (insert none (Option.some '' S)) =
      S.ncard + 1 - min (M.rk S + 1) M.rank := by
    rw [nullity_def, inter_eq_self_of_subset_left
        (insert_subset (show none ∈ M.freeExtend.E from mem_insert _ _) hA0_sub),
      ncard_insert_of_notMem (by simp) (hSfin.image Option.some),
      ncard_image_of_injective _ (Option.some_injective α), freeExtend_rk_insert_none hS]
  have hc1_eq : M.freeExtend.corank (insert none (Option.some '' S)) =
      M.rank - min (M.rk S + 1) M.rank := by
    rw [corank_def, freeExtend_rank, freeExtend_rk_insert_none hS]
  have h1 := M.rk_le_rank S; have h2 := M.rk_le_ncard hSfin
  have hnS : M.nullity S = S.ncard - M.rk S := by rw [nullity_def, inter_eq_self_of_subset_left hS]
  by_cases hcr : M.corank S = 0
  · have hrk_eq : M.rk S = M.rank := by rw [corank_def] at hcr; omega
    rw [hc0, hn0, hc1_eq, hn1_eq, hrk_eq, min_eq_right (by omega),
      show M.rank - M.rank = 0 by omega, show S.ncard + 1 - M.rank = M.nullity S + 1 by omega,
      hcr, pow_zero, pow_zero, one_mul, one_mul, pow_succ]; ring
  · have hrk_lt : M.rk S < M.rank := by rw [corank_def] at hcr; omega
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hcr)
    rw [hc0, hn0, hc1_eq, hn1_eq, min_eq_left (by omega),
      show M.rank - (M.rk S + 1) = c by rw [corank_def] at hc; omega,
      show S.ncard + 1 - (M.rk S + 1) = M.nullity S by omega,
      hc, zero_pow (Nat.succ_ne_zero c), zero_mul, mul_zero, pow_succ]; ring

/-- **Brylawski Free-Coextension Identity**: for every finite matroid `M` and `i ≤ M.rank`,
`M.freeCoextend.reducedWhitneyCount i = M.indepHVector i`. -/
theorem reducedWhitneyCount_freeCoextend_eq_indepHVector (M : Matroid α) [M.Finite]
    {i : ℕ} (hi : i ≤ M.rank) :
    M.freeCoextend.reducedWhitneyCount i = M.indepHVector i := by
  have hpoly : MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.freeCoextend.tuttePoly =
      Polynomial.X * MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly := by
    rw [freeCoextend_def, dual_tuttePoly, MvPolynomial.aeval_rename,
      show (![Polynomial.X, (0 : Polynomial ℤ)] ∘ Equiv.swap (0 : Fin 2) 1) = ![0, Polynomial.X]
        by ext j; fin_cases j <;> rfl,
      aeval_zero_X_freeExtend_tuttePoly, dual_tuttePoly, MvPolynomial.aeval_rename,
      show (![(1 : Polynomial ℤ), Polynomial.X] ∘ Equiv.swap (0 : Fin 2) 1) = ![Polynomial.X, 1]
        by ext j; fin_cases j <;> rfl]
  rw [reducedWhitneyCount_def, hpoly, freeCoextend_rank, ite_eq_left (by omega),
    show M.rank + 1 - i = (M.rank - i) + 1 by omega, coeff_X_mul, indepHVector_def,
    ite_eq_left hi]

/-! ### 4. Infinite-Field Representability Closure of `freeExtend` and `freeCoextend` -/
private lemma exists_notMem_biUnion_proper_submodules {K W ι : Type*} [Field K] [Infinite K]
    [AddCommGroup W] [Module K W] (s : Finset ι) (P : ι → Submodule K W)
    (hP : ∀ i ∈ s, P i < ⊤) : ∃ w : W, ∀ i ∈ s, w ∉ P i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a t hat ih =>
    obtain ⟨u, hu⟩ := ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    by_cases hua : u ∈ P a
    · obtain ⟨v, hv⟩ : ∃ v : W, v ∉ P a := by
        by_contra h; push Not at h
        exact (hP a (Finset.mem_insert_self a t)).ne (eq_top_iff.mpr fun x _ ↦ h x)
      have hbad : ({(0 : K)} ∪ ⋃ i ∈ t, {c : K | u + c • v ∈ P i}).Finite :=
        (finite_singleton 0).union <| t.finite_toSet.biUnion fun i hi ↦
          Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ by
            by_contra hne
            have hv_in : v ∈ P i := by
              have := (P i).smul_mem (c₁ - c₂)⁻¹
                (show (c₁ - c₂) • v ∈ P i by simpa [sub_smul] using (P i).sub_mem hc₁ hc₂)
              rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
            exact hu i hi (by simpa using (P i).sub_mem hc₁ ((P i).smul_mem c₁ hv_in))
      obtain ⟨c, _, hc⟩ := Set.infinite_univ.exists_notMem_finite hbad
      simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hc
      refine ⟨u + c • v, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun hia hmem ↦ hv ?_) (hc.2 i)⟩
      have hcv : c • v ∈ P a := add_sub_cancel_left u (c • v) ▸ (P a).sub_mem (hia ▸ hmem) hua
      simpa [smul_smul, inv_mul_cancel₀ hc.1] using (P a).smul_mem c⁻¹ hcv
    · exact ⟨u, fun i hi ↦ (Finset.mem_insert.mp hi).elim (· ▸ hua) (hu i)⟩

/-- Over any infinite field `K`, the single-element free extension `M.freeExtend` of a finite
`K`-representable matroid `M` is `K`-representable. -/
theorem IsRepresentableOver.freeExtend {K : Type*} [Field K] [Infinite K] [M.Finite]
    (hM : M.IsRepresentableOver K) : M.freeExtend.IsRepresentableOver K := by
  classical
  obtain ⟨v, hMv⟩ := (isRepresentableOver_def K M).mp hM
  let E : Set α := M.E; have hMv' : M = vectorMatroid K v E := hMv
  let _ : _root_.Finite E := M.ground_finite
  let W : Submodule K (E →₀ K) := Submodule.span K (v '' E)
  have hfinW : Module.finrank K W = M.rank := by rw [hMv', vectorMatroid_rank_eq_finrank K v E]
  let w : α → W := fun a ↦
    if ha : a ∈ E then ⟨v a, Submodule.subset_span (mem_image_of_mem v ha)⟩ else 0
  have hw_li : ∀ {J : Set α}, J ⊆ E → (LinearIndepOn K w J ↔ M.Indep J) := fun {J} hJE ↦ by
    rw [hMv', vectorMatroid_indep_iff_linearIndepOn, and_iff_right hJE]
    change LinearIndependent K (fun x : J ↦ w x.val) ↔ LinearIndependent K (fun x : J ↦ v x.val)
    rw [show (fun x : J ↦ v x.val) = W.subtype ∘ fun x : J ↦ w x.val from
      funext fun x ↦ by simp [w, hJE x.property], LinearMap.linearIndependent_iff W.subtype
          W.ker_subtype]
  have hw_finrank : ∀ {J : Set α}, J ⊆ E → LinearIndepOn K w J →
      Module.finrank K ↥(Submodule.span K (w '' J)) = J.ncard := fun {J} hJE hli ↦ by
    let _ : Fintype J := (M.set_finite J hJE).fintype
    rw [show w '' J = Set.range (fun x : J ↦ w x.val) by ext; simp, finrank_span_eq_card hli,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let idx : Finset (Finset α) :=
    M.ground_finite.toFinset.powerset.filter fun S ↦ Submodule.span K (w '' (S : Set α)) < ⊤
  obtain ⟨w₀, hw₀⟩ := exists_notMem_biUnion_proper_submodules idx
    (fun S ↦ Submodule.span K (w '' (S : Set α))) fun _ hS ↦ (Finset.mem_filter.mp hS).2
  let w' : Option α → W := fun | none => w₀ | some a => w a
  refine IsRepresentableOver.of_vectorMatroid (v := w') (ext_indep rfl fun I hIE ↦ ?_)
  rw [freeExtend_ground] at hIE
  rw [freeExtend_indep_iff, vectorMatroid_indep_iff_linearIndepOn, freeExtend_ground,
    and_iff_right hIE, and_iff_right hIE]
  set J : Set α := Option.some ⁻¹' I
  have hJE : J ⊆ E := fun a ha ↦ by
    rcases hIE ha with h0 | ⟨b, hbE, hb⟩
    · cases h0
    · cases hb; exact hbE
  have hJfin : J.Finite := M.set_finite J hJE
  have hli_some : LinearIndepOn K w' (Option.some '' J) ↔ LinearIndepOn K w J :=
    (linearIndependent_equiv' (Equiv.Set.image Option.some J (Option.some_injective α)) rfl).symm
  by_cases hnone : none ∈ I
  · have hIeq : I = insert none (Option.some '' J) := by ext (rfl | a) <;> simp [hnone, J]
    have hcard : I.encard = (J.ncard + 1 : ℕ) := by
      rw [hIeq, encard_insert_of_notMem (by simp), (Option.some_injective α).encard_image,
        ← hJfin.cast_ncard_eq]; rfl
    rw [hcard, ← M.cast_rank_eq, Nat.cast_le, hIeq, linearIndepOn_insert (by simp), hli_some,
      show w' '' (Option.some '' J) = w '' J by ext; simp [w'], hw_li hJE]
    refine ⟨fun ⟨hind, hle⟩ ↦ ⟨hind, ?_⟩, fun ⟨hind, hnotMem⟩ ↦ ⟨hind, ?_⟩⟩
    · have hspan_lt : Submodule.span K (w '' J) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
        have hfr := hw_finrank hJE ((hw_li hJE).mpr hind)
        rw [htop, finrank_top, hfinW] at hfr; omega
      simpa [w', hJfin.coe_toFinset] using hw₀ hJfin.toFinset (by
        rw [Finset.mem_filter, Finset.mem_powerset, ← Finset.coe_subset, hJfin.coe_toFinset,
          M.ground_finite.coe_toFinset]; exact ⟨hJE, hspan_lt⟩)
    · have hlt_fr := Submodule.finrank_lt (show Submodule.span K (w '' J) ≠ ⊤ from
        fun htop ↦ hnotMem (htop ▸ Submodule.mem_top))
      rw [hw_finrank hJE ((hw_li hJE).mpr hind), hfinW] at hlt_fr; omega
  · have hIeq : I = Option.some '' J := by ext (rfl | a) <;> simp [hnone, J]
    rw [hIeq, hli_some, hw_li hJE]
    refine ⟨fun h ↦ h.1, fun hind ↦ ⟨hind, ?_⟩⟩
    rw [(Option.some_injective α).encard_image, ← hJfin.cast_ncard_eq, ← M.cast_rank_eq,
      Nat.cast_le, ← hind.rk_eq_ncard]; exact M.rk_le_rank J

/-- Over any infinite field `K`, the Lenz–Brylawski single-element free coextension
`M.freeCoextend` of a finite `K`-representable matroid `M` is `K`-representable. -/
theorem IsRepresentableOver.freeCoextend {K : Type*} [Field K] [Infinite K] [M.Finite]
    (hM : M.IsRepresentableOver K) : M.freeCoextend.IsRepresentableOver K :=
  hM.dual.freeExtend.dual
end FreeExtensionAndCoextension
end Matroid
