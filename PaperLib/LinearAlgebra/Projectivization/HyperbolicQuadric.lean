module

public import PaperLib.LinearAlgebra.QuadraticForm.KleinQuadricSegre
public import Mathlib.Algebra.Field.ZMod

import PaperLib.LinearAlgebra.Projectivization.SubspaceAvoidance

/-!
# Characteristic-Free Witt Index, Hyperbolic Quadrics, and Projective Generalized Quadrangles

Characteristic-free geometry of hyperbolic quadrics $Q^+(3, K)$ in $\mathbb{P}_K(V)$
($\dim_K V = 4$) and their equivalence over finite fields with projective generalized quadrangles
of order $(q, 1)$:
1. `HasWittIndex`, similitude/isometry invariance, `hasWittIndex_kleinQuadric`, and
   `nondegenerate_and_hasWittIndex_two_iff_equivalent_kleinQuadric`.
2. `IsHyperbolicQuadric`, Klein-quadric image equivalence, `kleinLeftRuling` / `kleinRightRuling`,
   `kleinRulingEquiv`, point count $(q + 1)^2$, line count $2(q + 1)$, and two lines per point.
3. `IsProjectiveGQ`, point/line counts $(s + 1)(s t + 1)$ and $(t + 1)(s t + 1)$,
   `IsHyperbolicQuadric.isProjectiveGQ`, and Payne–Thas converse
   `isHyperbolicQuadric_of_isProjectiveGQ`.
4. Positive and negative witnesses on `Fin 4 → ZMod 2`.

## Main declarations

- `Projectivization.HasWittIndex`, `Projectivization.hasWittIndex_iff_of_isSimilitudeWith`,
  `Projectivization.hasWittIndex_iff_of_equivalent`,
  `Projectivization.hasWittIndex_kleinQuadric`,
  `Projectivization.ker_polarBilin_eq_bot_of_nondegenerate_of_finrank_eq_four`,
  `Projectivization.nondegenerate_and_hasWittIndex_two_iff_equivalent_kleinQuadric`.
- `Projectivization.IsHyperbolicQuadric`, `Projectivization.isHyperbolicQuadric_kleinQuadric`,
  `Projectivization.isHyperbolicQuadric_iff_exists_linearEquiv_kleinQuadric`,
  `Projectivization.kleinLeftRuling`, `Projectivization.kleinRightRuling`,
  `Projectivization.kleinRulingEquiv`, `Projectivization.IsHyperbolicQuadric.ncard_eq`,
  `Projectivization.IsHyperbolicQuadric.ncard_lines_eq`,
  `Projectivization.IsHyperbolicQuadric.ncard_lines_through_eq`.
- `Projectivization.IsProjectiveGQ`, `Projectivization.IsProjectiveGQ.ncard_points_eq`,
  `Projectivization.IsProjectiveGQ.ncard_lines_eq`,
  `Projectivization.IsHyperbolicQuadric.isProjectiveGQ`,
  `Projectivization.isHyperbolicQuadric_of_isProjectiveGQ`.
- `Projectivization.isHyperbolicQuadric_kleinQuadric_zmod_two`,
  `Projectivization.not_isHyperbolicQuadric_univ_zmod_two`,
  `Projectivization.isProjectiveGQ_kleinQuadric_zmod_two`,
  `Projectivization.not_isProjectiveGQ_univ_zmod_two`.

## References

* Bikramaditya Sahu, *A characterization of the planes meeting a hyperbolic quadric of
  $\PG(3,q)$ in a conic*, arXiv:2102.03813 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Projectivization

/-! ### 1. Characteristic-free Witt index and quaternary Witt-index-2 classification -/

section WittIndex

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Characteristic-free Witt index: `V` has an `m`-dimensional finite totally isotropic subspace
and every totally isotropic subspace of `V` is finite of `K`-dimension at most `m`. -/
def HasWittIndex (Q : QuadraticForm K V) (m : ℕ) : Prop :=
  (∃ U : Submodule K V, Q.IsTotallyIsotropic U ∧ Module.Finite K U ∧ Module.finrank K U = m) ∧
    ∀ U : Submodule K V, Q.IsTotallyIsotropic U → Module.Finite K U ∧ Module.finrank K U ≤ m

/-- Definitional unfolding of `Projectivization.HasWittIndex`. -/
theorem hasWittIndex_def (Q : QuadraticForm K V) (m : ℕ) :
    HasWittIndex Q m = ((∃ U : Submodule K V, Q.IsTotallyIsotropic U ∧ Module.Finite K U ∧
      Module.finrank K U = m) ∧ ∀ U : Submodule K V, Q.IsTotallyIsotropic U →
        Module.Finite K U ∧ Module.finrank K U ≤ m) := rfl

theorem hasWittIndex_iff {Q : QuadraticForm K V} {m : ℕ} :
    HasWittIndex Q m ↔ (∃ U : Submodule K V, Q.IsTotallyIsotropic U ∧ Module.Finite K U ∧
      Module.finrank K U = m) ∧ ∀ U : Submodule K V, Q.IsTotallyIsotropic U →
        Module.Finite K U ∧ Module.finrank K U ≤ m := Iff.rfl

/-- Uniqueness of the characteristic-free Witt index when it exists. -/
theorem HasWittIndex.eq {Q : QuadraticForm K V} {m₁ m₂ : ℕ}
    (h₁ : HasWittIndex Q m₁) (h₂ : HasWittIndex Q m₂) : m₁ = m₂ :=
  let ⟨⟨U₁, hU₁, _, h₁'⟩, hm₁⟩ := h₁; let ⟨⟨U₂, hU₂, _, h₂'⟩, hm₂⟩ := h₂
  le_antisymm (h₁' ▸ (hm₂ U₁ hU₁).2) (h₂' ▸ (hm₁ U₂ hU₂).2)

private lemma hasWittIndex_of_isSimilitudeWith {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] {Q₁ : QuadraticForm K M₁} {Q₂ : QuadraticForm K M₂}
    {e : M₁ ≃ₗ[K] M₂} {u : Kˣ} (he : QuadraticMap.IsSimilitudeWith Q₁ Q₂ (u : K) e.toLinearMap)
    {m : ℕ} (h₁ : HasWittIndex Q₁ m) : HasWittIndex Q₂ m := by
  obtain ⟨⟨U, hU, hfin, hdim⟩, hmax⟩ := h₁
  refine ⟨⟨U.map e.toLinearMap, (he.isTotallyIsotropic_map_iff U).mpr hU,
    by have := hfin; exact Module.Finite.equiv (e.submoduleMap U),
    (e.submoduleMap U).finrank_eq.symm.trans hdim⟩, fun T hT ↦ ?_⟩
  obtain ⟨hfin', hle'⟩ := hmax (T.map e.symm.toLinearMap)
    ((he.symm.isTotallyIsotropic_map_iff T).mpr hT)
  have heq := (e.symm.submoduleMap T).finrank_eq
  exact ⟨by have := hfin'; exact Module.Finite.equiv (e.symm.submoduleMap T).symm, by omega⟩

/-- A unit-multiplier linear-equivalence similitude preserves and reflects `HasWittIndex`. -/
theorem hasWittIndex_iff_of_isSimilitudeWith {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    {e : V ≃ₗ[K] W} {u : Kˣ} (he : QuadraticMap.IsSimilitudeWith Q₁ Q₂ (u : K) e.toLinearMap)
    (m : ℕ) : HasWittIndex Q₁ m ↔ HasWittIndex Q₂ m :=
  ⟨hasWittIndex_of_isSimilitudeWith he, hasWittIndex_of_isSimilitudeWith he.symm⟩

/-- Isometric equivalence (`QuadraticMap.Equivalent`) preserves and reflects `HasWittIndex`. -/
theorem hasWittIndex_iff_of_equivalent {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (h : Q₁.Equivalent Q₂) {m : ℕ} : HasWittIndex Q₁ m ↔ HasWittIndex Q₂ m :=
  let ⟨e⟩ := h; hasWittIndex_iff_of_isSimilitudeWith (u := 1)
    (QuadraticMap.isSimilitudeWith_one_iff.mpr fun x ↦ e.map_app x) m

private def polarRestrict (Q : QuadraticForm K V) (U : Submodule K V) : V →ₗ[K] Module.Dual K U :=
  { toFun := fun v ↦ (Q.polarBilin v).comp U.subtype
    map_add' := fun _ _ ↦ by ext; simp
    map_smul' := fun _ _ ↦ by ext; simp }

private lemma surjective_polarRestrict [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hker : LinearMap.ker Q.polarBilin = ⊥) (U : Submodule K V) :
    Function.Surjective (polarRestrict Q U) := fun f ↦ by
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  obtain ⟨v, hv⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    _root_.Subspace.dual_finrank_eq.symm).mp (LinearMap.ker_eq_bot.mp hker))
    (f.comp (U.projectionOnto U' hU'))
  exact ⟨v, LinearMap.ext fun u ↦ by
    change Q.polarBilin v u.val = f u
    rw [hv, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hU' u]⟩

private lemma two_mul_finrank_le_of_ker_polarBilin_eq_bot [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hker : LinearMap.ker Q.polarBilin = ⊥) {U : Submodule K V}
    (hU : Q.IsTotallyIsotropic U) : 2 * Module.finrank K U ≤ Module.finrank K V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (polarRestrict Q U)
  rw [LinearMap.range_eq_top.mpr (surjective_polarRestrict hker U), finrank_top,
    _root_.Subspace.dual_finrank_eq] at hrn
  have hle := Submodule.finrank_mono (show U ≤ LinearMap.ker (polarRestrict Q U) from
    fun v hv ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun u ↦ hU.polar_eq_zero hv u.property)
  omega

private lemma finrank_span_pair_of_linearIndependent {M : Type*} [AddCommGroup M] [Module K M]
    {v₀ v₁ : M} (hli : LinearIndependent K ![v₀, v₁]) :
    Module.finrank K (Submodule.span K {v₀, v₁}) = 2 := by
  have hr : Set.range ![v₀, v₁] = {v₀, v₁} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]

variable (K) in
/-- Over any field `K` (including characteristic `2`), `QuadraticForm.kleinQuadric K` has
characteristic-free Witt index `2`. -/
theorem hasWittIndex_kleinQuadric : HasWittIndex (QuadraticForm.kleinQuadric K) 2 := by
  let v₀ : Fin 4 → K := Pi.single 0 1; let v₁ : Fin 4 → K := Pi.single 1 1
  have hli : LinearIndependent K ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · simpa [v₀, v₁, Fin.sum_univ_two, Pi.single_apply] using congrFun hc 0
    · simpa [v₀, v₁, Fin.sum_univ_two, Pi.single_apply] using congrFun hc 1
  have hW : (QuadraticForm.kleinQuadric K).IsTotallyIsotropic (Submodule.span K {v₀, v₁}) := by
    rw [QuadraticMap.isTotallyIsotropic_iff]; intro _ hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx; simp [v₀, v₁]
  refine ⟨⟨_, hW, inferInstance, finrank_span_pair_of_linearIndependent hli⟩,
    fun U hU ↦ ⟨inferInstance, ?_⟩⟩
  have hb := two_mul_finrank_le_of_ker_polarBilin_eq_bot
    (QuadraticForm.ker_polarBilin_kleinQuadric (R := K)) hU
  rw [Module.finrank_fin_fun K] at hb; omega

/-- Over any field `K` (including characteristic `2`, perfect or imperfect), every nondegenerate
quadratic form on a `4`-dimensional `K`-vector space has `LinearMap.ker Q.polarBilin = ⊥`. -/
theorem ker_polarBilin_eq_bot_of_nondegenerate_of_finrank_eq_four
    (hV : Module.finrank K V = 4) {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) :
    LinearMap.ker Q.polarBilin = ⊥ := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  set N := LinearMap.ker Q.polarBilin
  by_cases h2 : (2 : K) = 0
  · have hdiag : ∀ v : V, QuadraticMap.polar Q v v = 0 := fun v ↦ by
      rw [QuadraticMap.polar_self, two_nsmul, ← two_mul, h2, zero_mul]
    have hN_le : Module.finrank K N ≤ 1 := by
      obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hQ.rank_rad_polar_le
      have hsub : N ≤ K ∙ (v₀ : V) := fun w hw ↦
        let ⟨a, ha⟩ := hv₀ ⟨w, hw⟩; Submodule.mem_span_singleton.mpr ⟨a, congrArg Subtype.val ha⟩
      by_cases hv0 : (v₀ : V) = 0
      · rw [hv0, Submodule.span_zero_singleton] at hsub
        rw [le_bot_iff.mp hsub, finrank_bot]; exact Nat.zero_le 1
      · exact (Submodule.finrank_mono hsub).trans_eq (finrank_span_singleton hv0)
    by_contra hN_ne; obtain ⟨n₀, hn₀N, hn₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN_ne
    have hN1 : Module.finrank K N = 1 := le_antisymm hN_le (by
      have hp := finrank_span_singleton (K := K) hn₀0
      have hm := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem n₀ N).mpr hn₀N)
      omega)
    obtain ⟨x, -, hxN⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr
      (show N ≠ ⊤ from fun htop ↦ by rw [htop, finrank_top, hV] at hN1; omega))
    obtain ⟨y', hy'⟩ : ∃ y' : V, QuadraticMap.polar Q x y' ≠ 0 := by
      by_contra! hall; exact hxN (LinearMap.mem_ker.mpr (LinearMap.ext fun y' ↦ hall y'))
    let y : V := (QuadraticMap.polar Q x y')⁻¹ • y'
    have hxy : QuadraticMap.polar Q x y = 1 := by
      rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hy']
    let π : V →ₗ[K] K × K := (Q.polarBilin x).prod (Q.polarBilin y)
    have hπ_surj : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr fun ⟨a, b⟩ ↦
      ⟨b • x + a • y, Prod.ext
        (by simp [π, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hdiag, hxy])
        (by simp [π, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hdiag,
          QuadraticMap.polar_comm Q y x, hxy])⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [hπ_surj, finrank_top, Module.finrank_prod, Module.finrank_self, hV] at hrn
    have hN_le_π : N ≤ LinearMap.ker π := fun n hn ↦ LinearMap.mem_ker.mpr <| Prod.ext
      (by change QuadraticMap.polar Q x n = 0; rw [QuadraticMap.polar_comm]
          exact LinearMap.congr_fun (LinearMap.mem_ker.mp hn) x)
      (by change QuadraticMap.polar Q y n = 0; rw [QuadraticMap.polar_comm]
          exact LinearMap.congr_fun (LinearMap.mem_ker.mp hn) y)
    obtain ⟨z, hzπ, hzN⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hN_le_π fun heq ↦ by
      rw [heq] at hN1; omega)
    have hdisj : N ⊓ (K ∙ z) = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro w ⟨hwN, hwz⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwz
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (inv_smul_smul₀ hc z ▸ N.smul_mem c⁻¹ hwN) hzN
    have hsup_eq : N ⊔ (K ∙ z) = LinearMap.ker π := Submodule.eq_of_le_of_finrank_eq
      (sup_le hN_le_π ((Submodule.span_singleton_le_iff_mem z _).mpr hzπ)) (by
        have hz0 : z ≠ 0 := fun h ↦ hzN (by rw [h]; exact N.zero_mem)
        have hg := Submodule.finrank_sup_add_finrank_inf_eq N (K ∙ z)
        rw [hdisj, finrank_bot, add_zero, hN1, finrank_span_singleton hz0] at hg; omega)
    obtain ⟨hzx, hzy⟩ : QuadraticMap.polar Q x z = 0 ∧ QuadraticMap.polar Q y z = 0 :=
      Prod.mk.inj (LinearMap.mem_ker.mp hzπ)
    refine hzN (LinearMap.mem_ker.mpr (LinearMap.ext fun v ↦ ?_))
    obtain ⟨n, hnN, cz, hcz, hw_eq⟩ := Submodule.mem_sup.mp (show
      v - (QuadraticMap.polar Q y v • x + QuadraticMap.polar Q x v • y) ∈ N ⊔ (K ∙ z) from
      hsup_eq.symm ▸ LinearMap.mem_ker.mpr (Prod.ext
        (by simp [π, QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
          QuadraticMap.polar_smul_right, hdiag, hxy])
        (by simp [π, QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
          QuadraticMap.polar_smul_right, hdiag, QuadraticMap.polar_comm Q y x, hxy])))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hcz
    have hzn : QuadraticMap.polar Q z n = 0 := by
      rw [QuadraticMap.polar_comm]; exact LinearMap.congr_fun (LinearMap.mem_ker.mp hnN) z
    change QuadraticMap.polar Q z v = 0; rw [eq_add_of_sub_eq' hw_eq.symm]
    simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_comm Q z x, QuadraticMap.polar_comm Q z y, hzx, hzy, hzn, hdiag]
  · rw [Submodule.eq_bot_iff]; intro m hm
    have hpol : QuadraticMap.polar Q m m = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hm) m
    rw [QuadraticMap.polar_self, two_nsmul, ← two_mul, mul_eq_zero] at hpol
    have hrad : m ∈ Q.radical := ⟨hpol.resolve_left h2, LinearMap.mem_ker.mp hm⟩
    rwa [hQ.radical_eq_bot, Submodule.mem_bot] at hrad

/-- **Characteristic-free quaternary classification**: over any field `K` (including characteristic
`2`), a quadratic form `Q` on a `4`-dimensional `K`-vector space `V` is nondegenerate and has
characteristic-free Witt index `2` iff `Q` is isometric to `QuadraticForm.kleinQuadric K`. -/
theorem nondegenerate_and_hasWittIndex_two_iff_equivalent_kleinQuadric
    (hV : Module.finrank K V = 4) {Q : QuadraticForm K V} :
    Q.Nondegenerate ∧ HasWittIndex Q 2 ↔ Q.Equivalent (QuadraticForm.kleinQuadric K) := by
  refine ⟨fun ⟨hQ, hw⟩ ↦ ?_, fun ⟨e⟩ ↦
    ⟨e.nondegenerate_iff.mpr QuadraticForm.nondegenerate_kleinQuadric,
      (hasWittIndex_iff_of_equivalent ⟨e⟩).mpr (hasWittIndex_kleinQuadric K)⟩⟩
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  have hp_self : ∀ {w : V}, Q w = 0 → QuadraticMap.polar Q w w = 0 := fun hw' ↦ by
    rw [QuadraticMap.polar_self, hw', smul_zero]
  have hker := ker_polarBilin_eq_bot_of_nondegenerate_of_finrank_eq_four hV hQ
  obtain ⟨⟨U, hU, _, hdimU⟩, -⟩ := hw
  let bU : Module.Basis (Fin 2) K U := Module.finBasisOfFinrankEq K U hdimU
  let e₀ : V := bU 0; let e₁ : V := bU 1
  have hQe₀ : Q e₀ = 0 := hU.apply_eq_zero (bU 0).property
  have hQe₁ : Q e₁ = 0 := hU.apply_eq_zero (bU 1).property
  have hp01 : QuadraticMap.polar Q e₀ e₁ = 0 := hU.polar_eq_zero (bU 0).property (bU 1).property
  have hp10 : QuadraticMap.polar Q e₁ e₀ = 0 := by rw [QuadraticMap.polar_comm, hp01]
  obtain ⟨y₃, hy₃⟩ := surjective_polarRestrict hker U (bU.coord 0)
  obtain ⟨y₂, hy₂⟩ := surjective_polarRestrict hker U (-bU.coord 1)
  have hy₃0 : QuadraticMap.polar Q y₃ e₀ = 1 := by
    simpa [polarRestrict, e₀] using LinearMap.congr_fun hy₃ (bU 0)
  have hy₃1 : QuadraticMap.polar Q y₃ e₁ = 0 := by
    simpa [polarRestrict, e₁] using LinearMap.congr_fun hy₃ (bU 1)
  have hy₂0 : QuadraticMap.polar Q y₂ e₀ = 0 := by
    simpa [polarRestrict, e₀] using LinearMap.congr_fun hy₂ (bU 0)
  have hy₂1 : QuadraticMap.polar Q y₂ e₁ = -1 := by
    simpa [polarRestrict, e₁] using LinearMap.congr_fun hy₂ (bU 1)
  let e₃ : V := y₃ + (-Q y₃) • e₀; let z₂ : V := y₂ + Q y₂ • e₁
  have hp30 : QuadraticMap.polar Q e₃ e₀ = 1 := by
    simp [e₃, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hy₃0, hp_self hQe₀]
  have hp31 : QuadraticMap.polar Q e₃ e₁ = 0 := by
    simp [e₃, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hy₃1, hp01]
  have hQe₃ : Q e₃ = 0 := by
    simp [e₃, QuadraticMap.map_add Q, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_right, hQe₀, hy₃0]
  have hQz₂ : Q z₂ = 0 := by
    simp [z₂, QuadraticMap.map_add Q, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_right, hQe₁, hy₂1]
  have hpz₂0 : QuadraticMap.polar Q z₂ e₀ = 0 := by
    simp [z₂, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hy₂0, hp10]
  have hpz₂1 : QuadraticMap.polar Q z₂ e₁ = -1 := by
    simp [z₂, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hy₂1, hp_self hQe₁]
  let e₂ : V := z₂ + (-QuadraticMap.polar Q z₂ e₃) • e₀
  have hQe₂ : Q e₂ = 0 := by
    simp [e₂, QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right,
      hQz₂, hQe₀, hpz₂0]
  have hp20 : QuadraticMap.polar Q e₂ e₀ = 0 := by
    simp [e₂, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hpz₂0, hp_self hQe₀]
  have hp21 : QuadraticMap.polar Q e₂ e₁ = -1 := by
    simp [e₂, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hpz₂1, hp01]
  have hp23 : QuadraticMap.polar Q e₂ e₃ = 0 := by
    simp [e₂, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_comm Q e₀ e₃, hp30]
  have hli : LinearIndependent K ![e₀, e₁, e₂, e₃] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hs : c 0 • e₀ + c 1 • e₁ + c 2 • e₂ + c 3 • e₃ = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hc
    have hc0 : c 0 = 0 := by
      simpa [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_comm Q e₀ e₃, QuadraticMap.polar_comm Q e₁ e₃,
        hp30, hp31, hp23, hp_self hQe₃] using congrArg (fun w ↦ QuadraticMap.polar Q w e₃) hs
    have hc1 : c 1 = 0 := by
      simpa [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_comm Q e₀ e₂, QuadraticMap.polar_comm Q e₁ e₂,
        QuadraticMap.polar_comm Q e₃ e₂, hp20, hp21, hp_self hQe₂, hp23] using
        congrArg (fun w ↦ QuadraticMap.polar Q w e₂) hs
    have hc3 : c 3 = 0 := by
      simpa [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        hp_self hQe₀, hp10, hp20, hp30] using congrArg (fun w ↦ QuadraticMap.polar Q w e₀) hs
    have hc2 : c 2 = 0 := by
      simpa [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        hp01, hp_self hQe₁, hp21, hp31] using congrArg (fun w ↦ QuadraticMap.polar Q w e₁) hs
    intro i; fin_cases i <;> assumption
  have hspan : ⊤ ≤ Submodule.span K (Set.range ![e₀, e₁, e₂, e₃]) :=
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans
      (by rw [Fintype.card_fin, hV]))).ge
  let b : Module.Basis (Fin 4) K V := Module.Basis.mk hli hspan
  have hb : ∀ i, b i = ![e₀, e₁, e₂, e₃] i := fun i ↦ Module.Basis.mk_apply hli hspan i
  refine ⟨{ b.equivFun with map_app' := fun v ↦ ?_ }⟩
  set x := b.equivFun v
  have hv_eq : v = (x 0 • e₀ + x 1 • e₁) + (x 2 • e₂ + x 3 • e₃) := by
    have hsr := (b.sum_repr v).symm; rw [Fin.sum_univ_four] at hsr
    simpa [x, Module.Basis.equivFun_apply, hb, add_assoc] using hsr
  have hQ01 : Q (x 0 • e₀ + x 1 • e₁) = 0 := by
    simp [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, hQe₀, hQe₁, hp01]
  have hQ23 : Q (x 2 • e₂ + x 3 • e₃) = 0 := by
    simp [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, hQe₂, hQe₃, hp23]
  change QuadraticForm.kleinQuadric K x = Q v
  rw [hv_eq, QuadraticMap.map_add Q, hQ01, hQ23, zero_add, zero_add,
    QuadraticForm.kleinQuadric_apply]
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_comm Q e₀ e₂, QuadraticMap.polar_comm Q e₀ e₃,
    QuadraticMap.polar_comm Q e₁ e₂, QuadraticMap.polar_comm Q e₁ e₃, hp20, hp30, hp21, hp31,
    smul_eq_mul]
  ring

end WittIndex

/-! ### 2. Hyperbolic quadrics in `ℙ K V` (`finrank = 4`) and ruling lines -/

section HyperbolicQuadric

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A subset `ℋ ⊆ ℙ K V` is a *hyperbolic quadric* ($Q^+(3, K)$) if `Module.finrank K V = 4` and
`ℋ = projectiveQuadric Q` for some nondegenerate `Q` of characteristic-free Witt index `2`. -/
def IsHyperbolicQuadric (ℋ : Set (ℙ K V)) : Prop :=
  Module.finrank K V = 4 ∧
    ∃ Q : QuadraticForm K V, Q.Nondegenerate ∧ HasWittIndex Q 2 ∧ ℋ = projectiveQuadric Q

/-- Definitional unfolding of `Projectivization.IsHyperbolicQuadric`. -/
theorem isHyperbolicQuadric_def (ℋ : Set (ℙ K V)) :
    IsHyperbolicQuadric ℋ = (Module.finrank K V = 4 ∧
      ∃ Q : QuadraticForm K V, Q.Nondegenerate ∧ HasWittIndex Q 2 ∧ ℋ = projectiveQuadric Q) := rfl

theorem isHyperbolicQuadric_iff {ℋ : Set (ℙ K V)} :
    IsHyperbolicQuadric ℋ ↔ Module.finrank K V = 4 ∧
      ∃ Q : QuadraticForm K V, Q.Nondegenerate ∧ HasWittIndex Q 2 ∧ ℋ = projectiveQuadric Q :=
  Iff.rfl

variable (K) in
/-- Over any field `K`, `projectiveQuadric (QuadraticForm.kleinQuadric K)` is hyperbolic. -/
theorem isHyperbolicQuadric_kleinQuadric :
    IsHyperbolicQuadric (projectiveQuadric (QuadraticForm.kleinQuadric K)) :=
  ⟨Module.finrank_fin_fun K, QuadraticForm.kleinQuadric K,
    QuadraticForm.nondegenerate_kleinQuadric, hasWittIndex_kleinQuadric K, rfl⟩

private lemma projectiveQuadric_eq_image_of_isometry {M₁ M₂ : Type*} [AddCommGroup M₁]
    [Module K M₁] [AddCommGroup M₂] [Module K M₂] {Q₁ : QuadraticForm K M₁}
    {Q₂ : QuadraticForm K M₂} (iso : Q₁.IsometryEquiv Q₂) :
    projectiveQuadric Q₁ = mapEquiv iso.toLinearEquiv.symm '' projectiveQuadric Q₂ := by
  have hsim : QuadraticMap.IsSimilitudeWith Q₁ Q₂ ((1 : Kˣ) : K) iso.toLinearEquiv.toLinearMap :=
    QuadraticMap.isSimilitudeWith_one_iff.mpr fun v ↦ iso.map_app v
  ext p; rw [← mapEquiv_symm, Set.mem_image_equiv, Equiv.symm_symm,
    mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith hsim]

private lemma isHyperbolicQuadric_image_mapEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (e : M₁ ≃ₗ[K] M₂) {S : Set (ℙ K M₁)}
    (hS : IsHyperbolicQuadric S) : IsHyperbolicQuadric (mapEquiv e '' S) := by
  obtain ⟨hM₁, Q, hQ, hw, rfl⟩ := hS
  let hiso : (Q.comp e.symm.toLinearMap).IsometryEquiv Q := { e.symm with map_app' := fun _ ↦ rfl }
  exact ⟨e.finrank_eq.symm.trans hM₁, Q.comp e.symm.toLinearMap, hiso.nondegenerate_iff.mpr hQ,
    (hasWittIndex_iff_of_equivalent ⟨hiso⟩).mpr hw,
    (projectiveQuadric_eq_image_of_isometry hiso).symm⟩

/-- `IsHyperbolicQuadric` is preserved and reflected by `mapEquiv e`. -/
theorem isHyperbolicQuadric_image_mapEquiv_iff (e : V ≃ₗ[K] W) {ℋ : Set (ℙ K V)} :
    IsHyperbolicQuadric (mapEquiv e '' ℋ) ↔ IsHyperbolicQuadric ℋ :=
  ⟨fun h ↦ by
    have h' := isHyperbolicQuadric_image_mapEquiv e.symm h
    rwa [Set.image_image, show (fun x ↦ mapEquiv e.symm (mapEquiv e x)) = id from
      funext fun x ↦ (mapEquiv e).symm_apply_apply x, Set.image_id] at h',
    isHyperbolicQuadric_image_mapEquiv e⟩

/-- Over any field `K`, `ℋ ⊆ ℙ K V` is a hyperbolic quadric iff `ℋ` is the image of
`projectiveQuadric (QuadraticForm.kleinQuadric K)` under `mapEquiv e.symm` for some
`e : V ≃ₗ[K] (Fin 4 → K)`. -/
theorem isHyperbolicQuadric_iff_exists_linearEquiv_kleinQuadric {ℋ : Set (ℙ K V)} :
    IsHyperbolicQuadric ℋ ↔ ∃ e : V ≃ₗ[K] (Fin 4 → K),
      ℋ = mapEquiv e.symm '' projectiveQuadric (QuadraticForm.kleinQuadric K) := by
  refine ⟨fun ⟨hV, Q, hQ, hw, hℋ⟩ ↦ ?_, fun ⟨e, hℋ⟩ ↦ ?_⟩
  · subst hℋ
    obtain ⟨iso⟩ := (nondegenerate_and_hasWittIndex_two_iff_equivalent_kleinQuadric hV).mp ⟨hQ, hw⟩
    exact ⟨iso.toLinearEquiv, projectiveQuadric_eq_image_of_isometry iso⟩
  · rw [hℋ, isHyperbolicQuadric_image_mapEquiv_iff]; exact isHyperbolicQuadric_kleinQuadric K

/-- Left Segre ruling line `{kleinSegreEmbedding K (p, q) | q}` on the Klein quadric. -/
noncomputable def kleinLeftRuling (p : ℙ K (Fin 2 → K)) : Subspace K (Fin 4 → K) :=
  (LinearMap.range ({
    toFun := fun v ↦ QuadraticForm.kleinSegreVec p.rep v
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
    map_smul' := fun c v ↦ QuadraticForm.kleinSegreVec_smul_right c p.rep v } :
      (Fin 2 → K) →ₗ[K] (Fin 4 → K))).projectivization

/-- Right Segre ruling line `{kleinSegreEmbedding K (p, q) | p}` on the Klein quadric. -/
noncomputable def kleinRightRuling (q : ℙ K (Fin 2 → K)) : Subspace K (Fin 4 → K) :=
  Subspace.map (Matrix.mulVecLin (QuadraticForm.kleinSwapMatrix K))
    QuadraticForm.mulVecLin_kleinSwapMatrix_injective (kleinLeftRuling q)

@[simp, grind =]
theorem coe_kleinLeftRuling (p : ℙ K (Fin 2 → K)) :
    (kleinLeftRuling p : Set (ℙ K (Fin 4 → K))) =
      Set.range (fun q ↦ QuadraticForm.kleinSegreEmbedding K (p, q)) := by
  ext z; refine ⟨fun hz ↦ ?_, ?_⟩
  · induction z using ind with | h w hw =>
    obtain ⟨v, rfl⟩ := (Submodule.mk_mem_projectivization_iff _ hw).mp hz
    have hv : v ≠ 0 := fun h ↦ hw (by subst h; ext i; fin_cases i <;> simp)
    refine ⟨mk K v hv, ?_⟩
    conv_lhs => rw [← p.mk_rep]
    exact QuadraticForm.kleinSegreEmbedding_mk p.rep_ne_zero hv
  · rintro ⟨q, rfl⟩; induction q using ind with | h v hv =>
    dsimp only
    have hseg : QuadraticForm.kleinSegreEmbedding K (p, mk K v hv) =
        mk K (QuadraticForm.kleinSegreVec p.rep v)
          (QuadraticForm.kleinSegreVec_ne_zero p.rep_ne_zero hv) := by
      conv_lhs => rw [← p.mk_rep]
      rfl
    rw [SetLike.mem_coe, hseg, kleinLeftRuling, Submodule.mk_mem_projectivization_iff]
    exact ⟨v, rfl⟩

@[simp, grind =]
theorem coe_kleinRightRuling (q : ℙ K (Fin 2 → K)) :
    (kleinRightRuling q : Set (ℙ K (Fin 4 → K))) =
      Set.range (fun p ↦ QuadraticForm.kleinSegreEmbedding K (p, q)) := by
  rw [kleinRightRuling, Subspace.coe_map, coe_kleinLeftRuling, ← Set.range_comp]
  exact congrArg Set.range
    (funext fun p ↦ QuadraticForm.map_kleinSwapMatrix_kleinSegreEmbedding q p)

@[simp]
theorem finrank_submodule_kleinLeftRuling (p : ℙ K (Fin 2 → K)) :
    Module.finrank K (kleinLeftRuling p).submodule = 2 := by
  rw [kleinLeftRuling, Subspace.submodule.apply_symm_apply, LinearMap.finrank_range_of_inj,
    Module.finrank_fin_fun K]
  rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
  exact QuadraticForm.kleinSegreVec_ne_zero p.rep_ne_zero hv0 hv

@[simp]
theorem finrank_submodule_kleinRightRuling (q : ℙ K (Fin 2 → K)) :
    Module.finrank K (kleinRightRuling q).submodule = 2 := by
  rw [kleinRightRuling, Subspace.submodule_map]
  exact (Submodule.equivMapOfInjective _
    QuadraticForm.mulVecLin_kleinSwapMatrix_injective _).finrank_eq.symm.trans
    (finrank_submodule_kleinLeftRuling q)

private lemma mem_kleinLeftRuling_iff (p p' q' : ℙ K (Fin 2 → K)) :
    QuadraticForm.kleinSegreEmbedding K (p', q') ∈ kleinLeftRuling p ↔ p' = p := by
  rw [← SetLike.mem_coe, coe_kleinLeftRuling, Set.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ (Prod.mk.inj (QuadraticForm.kleinSegreEmbedding_injective h)).1.symm,
    fun h ↦ ⟨q', by rw [h]⟩⟩

private lemma mem_kleinRightRuling_iff (q p' q' : ℙ K (Fin 2 → K)) :
    QuadraticForm.kleinSegreEmbedding K (p', q') ∈ kleinRightRuling q ↔ q' = q := by
  rw [← SetLike.mem_coe, coe_kleinRightRuling, Set.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ (Prod.mk.inj (QuadraticForm.kleinSegreEmbedding_injective h)).2.symm,
    fun h ↦ ⟨p', by rw [h]⟩⟩

private lemma kleinLeftRuling_ne_kleinRightRuling (p q : ℙ K (Fin 2 → K)) :
    kleinLeftRuling p ≠ kleinRightRuling q := by
  classical
  let q₀ : ℙ K (Fin 2 → K) := mk K ![(1 : K), 0] (fun h ↦ one_ne_zero (congrFun h (0 : Fin 2)))
  let q₁ : ℙ K (Fin 2 → K) := mk K ![(0 : K), 1] (fun h ↦ one_ne_zero (congrFun h (1 : Fin 2)))
  have hq01 : q₀ ≠ q₁ := fun h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff K _ _ _ _).mp h
    exact (one_ne_zero (α := K)) (by simpa [Units.smul_def] using (congrFun hc 0).symm)
  obtain ⟨q', hq'⟩ : ∃ q' : ℙ K (Fin 2 → K), q' ≠ q :=
    if h : q = q₀ then ⟨q₁, h ▸ hq01.symm⟩ else ⟨q₀, Ne.symm h⟩
  intro heq; have hm := (mem_kleinLeftRuling_iff p p q').mpr rfl
  rw [heq, mem_kleinRightRuling_iff] at hm; exact hq' hm

private lemma exists_distinct_mem_of_finrank_eq_two {L : Subspace K V}
    (hL : Module.finrank K L.submodule = 2) : ∃ x y : ℙ K V, x ∈ L ∧ y ∈ L ∧ x ≠ y := by
  have : FiniteDimensional K L.submodule := Module.finite_of_finrank_eq_succ hL
  let b : Module.Basis (Fin 2) K L.submodule := Module.finBasisOfFinrankEq K L.submodule hL
  have hb0 : (b 0 : V) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hb1 : (b 1 : V) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
  refine ⟨mk K (b 0 : V) hb0, mk K (b 1 : V) hb1, (Subspace.mem_submodule_iff L hb0).mp
      (b 0).property,
    (Subspace.mem_submodule_iff L hb1).mp (b 1).property, fun heq ↦ ?_⟩
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff K _ _ _ _).mp heq
  have hrel : (c : K) • b 1 + (-1 : K) • b 0 = 0 := Subtype.ext <| by
    rw [Submodule.coe_zero, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
      neg_one_smul, ← sub_eq_add_neg, ← Units.smul_def, hc, sub_self]
  exact one_ne_zero <| neg_eq_zero.mp <| Fintype.linearIndependent_iff.mp b.linearIndependent
    ![(-1 : K), (c : K)] (by simpa [Fin.sum_univ_two, add_comm] using hrel) 0

private lemma eq_joinLine_of_finrank_eq_two {L : Subspace K V}
    (hL : Module.finrank K L.submodule = 2) {x y : ℙ K V} (hx : x ∈ L) (hy : y ∈ L)
    (hne : x ≠ y) : joinLine x y = L := by
  have : FiniteDimensional K L.submodule := Module.finite_of_finrank_eq_succ hL
  exact Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
    (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hx, hy⟩))
    ((finrank_submodule_joinLine_eq_two_iff.mpr hne).trans hL.symm))

variable (K) in
/-- **Complete classification of projective lines on `projectiveQuadric (kleinQuadric K)`**:
every projective line contained in the Klein quadric belongs uniquely either to the left Segre
ruling or to the right Segre ruling. -/
noncomputable def kleinRulingEquiv :
    (ℙ K (Fin 2 → K) ⊕ ℙ K (Fin 2 → K)) ≃ {l : Subspace K (Fin 4 → K) //
      Module.finrank K l.submodule = 2 ∧
        (l : Set (ℙ K (Fin 4 → K))) ⊆ projectiveQuadric (QuadraticForm.kleinQuadric K)} :=
  Equiv.ofBijective
    (Sum.elim
      (fun p ↦ ⟨kleinLeftRuling p, finrank_submodule_kleinLeftRuling p, by
        rw [coe_kleinLeftRuling]; rintro _ ⟨q, rfl⟩
        exact QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric (p, q)⟩)
      (fun q ↦ ⟨kleinRightRuling q, finrank_submodule_kleinRightRuling q, by
        rw [coe_kleinRightRuling]; rintro _ ⟨p, rfl⟩
        exact QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric (p, q)⟩))
    ⟨by
      let p₀ : ℙ K (Fin 2 → K) := mk K ![(1 : K), 0] (fun hc ↦ one_ne_zero (congrFun hc 0))
      rintro (p₁ | q₁) (p₂ | q₂) h
      · have heq : kleinLeftRuling p₁ = kleinLeftRuling p₂ := congrArg Subtype.val h
        have hm := (mem_kleinLeftRuling_iff p₁ p₁ p₀).mpr rfl
        rw [heq, mem_kleinLeftRuling_iff] at hm; exact congrArg Sum.inl hm
      · exact absurd (congrArg Subtype.val h) (kleinLeftRuling_ne_kleinRightRuling p₁ q₂)
      · exact absurd (congrArg Subtype.val h).symm (kleinLeftRuling_ne_kleinRightRuling p₂ q₁)
      · have heq : kleinRightRuling q₁ = kleinRightRuling q₂ := congrArg Subtype.val h
        have hm := (mem_kleinRightRuling_iff q₁ p₀ q₁).mpr rfl
        rw [heq, mem_kleinRightRuling_iff] at hm; exact congrArg Sum.inr hm,
     fun ⟨l, hl_dim, hl_sub⟩ ↦ by
      obtain ⟨z₁, z₂, hz₁, hz₂, hne⟩ := exists_distinct_mem_of_finrank_eq_two hl_dim
      obtain ⟨⟨p₁, q₁⟩, rfl⟩ : z₁ ∈ Set.range (QuadraticForm.kleinSegreEmbedding K) := by
        rw [QuadraticForm.range_kleinSegreEmbedding]; exact hl_sub hz₁
      obtain ⟨⟨p₂, q₂⟩, rfl⟩ : z₂ ∈ Set.range (QuadraticForm.kleinSegreEmbedding K) := by
        rw [QuadraticForm.range_kleinSegreEmbedding]; exact hl_sub hz₂
      have hj := eq_joinLine_of_finrank_eq_two hl_dim hz₁ hz₂ hne
      have horth := (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal
        (QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric _)
        (QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric _)).mp (hj.symm ▸ hl_sub)
      rcases (QuadraticForm.arePolarOrthogonal_kleinSegreEmbedding_iff p₁ q₁ p₂ q₂).mp horth with
        rfl | rfl
      · exact ⟨Sum.inl p₁, Subtype.ext <| (eq_joinLine_of_finrank_eq_two
          (finrank_submodule_kleinLeftRuling p₁) ((mem_kleinLeftRuling_iff p₁ p₁ q₁).mpr rfl)
          ((mem_kleinLeftRuling_iff p₁ p₁ q₂).mpr rfl) hne).symm.trans hj⟩
      · exact ⟨Sum.inr q₁, Subtype.ext <| (eq_joinLine_of_finrank_eq_two
          (finrank_submodule_kleinRightRuling q₁) ((mem_kleinRightRuling_iff q₁ p₁ q₁).mpr rfl)
          ((mem_kleinRightRuling_iff q₁ p₂ q₁).mpr rfl) hne).symm.trans hj⟩⟩

private def subspaceMapEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (e : M₁ ≃ₗ[K] M₂) : Subspace K M₁ ≃ Subspace K M₂ where
  toFun := Subspace.map e.toLinearMap e.injective
  invFun := Subspace.map e.symm.toLinearMap e.symm.injective
  left_inv _ := by
    rw [← Subspace.map_comp]; exact Subspace.submodule.injective (by simp [e.symm_comp])
  right_inv _ := by
    rw [← Subspace.map_comp]; exact Subspace.submodule.injective (by simp [e.comp_symm])

private lemma coe_subspaceMapEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (e : M₁ ≃ₗ[K] M₂) (L : Subspace K M₁) :
    (subspaceMapEquiv e L : Set (ℙ K M₂)) = mapEquiv e '' (L : Set (ℙ K M₁)) := by
  change (Subspace.map e.toLinearMap e.injective L : Set (ℙ K M₂)) = _; rw [Subspace.coe_map]; rfl

private lemma mem_subspaceMapEquiv_iff {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (e : M₁ ≃ₗ[K] M₂) {L : Subspace K M₁} {p : ℙ K M₁} :
    mapEquiv e p ∈ subspaceMapEquiv e L ↔ p ∈ L := by
  rw [← SetLike.mem_coe, coe_subspaceMapEquiv, Set.mem_image_equiv, Equiv.symm_apply_apply,
    SetLike.mem_coe]

private lemma finrank_subspaceMapEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (e : M₁ ≃ₗ[K] M₂) (L : Subspace K M₁) :
    Module.finrank K (subspaceMapEquiv e L).submodule = Module.finrank K L.submodule := by
  change Module.finrank K (Subspace.map e.toLinearMap e.injective L).submodule = _
  rw [Subspace.submodule_map, e.finrank_map_eq]

private lemma lines_in_image_mapEquiv (e : V ≃ₗ[K] W) (S : Set (ℙ K V)) :
    {l : Subspace K W | Module.finrank K l.submodule = 2 ∧ (l : Set (ℙ K W)) ⊆ mapEquiv e '' S} =
      subspaceMapEquiv e ''
        {l : Subspace K V | Module.finrank K l.submodule = 2 ∧ (l : Set (ℙ K V)) ⊆ S} := by
  ext l; constructor
  · intro ⟨hdim, hsub⟩
    refine ⟨subspaceMapEquiv e.symm l, ⟨(finrank_subspaceMapEquiv e.symm l).trans hdim, ?_⟩,
      (subspaceMapEquiv e).apply_symm_apply l⟩
    rw [coe_subspaceMapEquiv]; rintro _ ⟨w, hw, rfl⟩; obtain ⟨y, hy, hyw⟩ := hsub hw
    rwa [show mapEquiv e.symm w = y by rw [← hyw]; exact (mapEquiv e).symm_apply_apply y]
  · rintro ⟨l₀, ⟨hd₀, hs₀⟩, rfl⟩
    exact ⟨(finrank_subspaceMapEquiv e l₀).trans hd₀, by
      rw [coe_subspaceMapEquiv]; exact Set.image_mono hs₀⟩

private lemma klein_lines_through_eq (p q : ℙ K (Fin 2 → K)) :
    {l : Subspace K (Fin 4 → K) | Module.finrank K l.submodule = 2 ∧
      (l : Set (ℙ K (Fin 4 → K))) ⊆ projectiveQuadric (QuadraticForm.kleinQuadric K) ∧
      QuadraticForm.kleinSegreEmbedding K (p, q) ∈ l} =
      {kleinLeftRuling p, kleinRightRuling q} := by
  ext l; refine ⟨fun ⟨hl_dim, hl_sub, hzl⟩ ↦ ?_, ?_⟩
  · obtain ⟨s, hs⟩ := (kleinRulingEquiv K).surjective ⟨l, hl_dim, hl_sub⟩
    have hl_eq := (congrArg Subtype.val hs).symm
    rcases s with p' | q'
    · dsimp only [kleinRulingEquiv, Equiv.ofBijective_apply, Sum.elim_inl] at hl_eq; subst hl_eq
      exact ((mem_kleinLeftRuling_iff p' p q).mp hzl) ▸ Set.mem_insert _ _
    · dsimp only [kleinRulingEquiv, Equiv.ofBijective_apply, Sum.elim_inr] at hl_eq; subst hl_eq
      exact ((mem_kleinRightRuling_iff q' p q).mp hzl) ▸ Set.mem_insert_of_mem _ rfl
  · rintro (rfl | rfl)
    · exact ⟨finrank_submodule_kleinLeftRuling p, by
        rw [coe_kleinLeftRuling]; rintro _ ⟨q', rfl⟩
        exact QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric (p, q'),
        (mem_kleinLeftRuling_iff p p q).mpr rfl⟩
    · exact ⟨finrank_submodule_kleinRightRuling q, by
        rw [coe_kleinRightRuling]; rintro _ ⟨p', rfl⟩
        exact QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric (p', q),
        (mem_kleinRightRuling_iff q p q).mpr rfl⟩

/-- Over any field `K`, every point `x` on a hyperbolic quadric `ℋ` lies on finitely many — and in
fact **precisely `2`** — projective lines contained in `ℋ`. -/
theorem IsHyperbolicQuadric.ncard_lines_through_eq {ℋ : Set (ℙ K V)}
    (hℋ : IsHyperbolicQuadric ℋ) {x : ℙ K V} (hx : x ∈ ℋ) :
    {l : Subspace K V |
      Module.finrank K l.submodule = 2 ∧ (l : Set (ℙ K V)) ⊆ ℋ ∧ x ∈ l}.Finite ∧
    {l : Subspace K V |
      Module.finrank K l.submodule = 2 ∧ (l : Set (ℙ K V)) ⊆ ℋ ∧ x ∈ l}.ncard = 2 := by
  obtain ⟨e, rfl⟩ := isHyperbolicQuadric_iff_exists_linearEquiv_kleinQuadric.mp hℋ
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨⟨p, q⟩, rfl⟩ : z ∈ Set.range (QuadraticForm.kleinSegreEmbedding K) := by
    rwa [QuadraticForm.range_kleinSegreEmbedding]
  have himg : {l : Subspace K V | Module.finrank K l.submodule = 2 ∧
      (l : Set (ℙ K V)) ⊆ mapEquiv e.symm '' projectiveQuadric (QuadraticForm.kleinQuadric K) ∧
      mapEquiv e.symm (QuadraticForm.kleinSegreEmbedding K (p, q)) ∈ l} =
      subspaceMapEquiv e.symm '' {kleinLeftRuling p, kleinRightRuling q} := by
    rw [← klein_lines_through_eq p q]; ext l; constructor
    · intro ⟨hdim, hsub, hxl⟩
      have hmem : l ∈ subspaceMapEquiv e.symm '' {l₀ | Module.finrank K l₀.submodule = 2 ∧
          (l₀ : Set _) ⊆ projectiveQuadric (QuadraticForm.kleinQuadric K)} := by
        rw [← lines_in_image_mapEquiv]; exact ⟨hdim, hsub⟩
      obtain ⟨l₀, ⟨hd₀, hs₀⟩, rfl⟩ := hmem
      exact ⟨l₀, ⟨hd₀, hs₀, (mem_subspaceMapEquiv_iff e.symm).mp hxl⟩, rfl⟩
    · rintro ⟨l₀, ⟨hd₀, hs₀, hx₀⟩, rfl⟩
      exact ⟨(finrank_subspaceMapEquiv e.symm l₀).trans hd₀,
        by rw [coe_subspaceMapEquiv]; exact Set.image_mono hs₀,
        (mem_subspaceMapEquiv_iff e.symm).mpr hx₀⟩
  rw [himg]; exact ⟨Set.toFinite _, by
    rw [Set.ncard_image_of_injective _ (subspaceMapEquiv e.symm).injective,
      Set.ncard_pair (kleinLeftRuling_ne_kleinRightRuling p q)]⟩

end HyperbolicQuadric

section FiniteHyperbolicQuadric

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- Over a finite field `F`, every hyperbolic quadric `ℋ ⊆ ℙ F V` has `(Nat.card F + 1) ^ 2`
points. -/
theorem IsHyperbolicQuadric.ncard_eq {ℋ : Set (ℙ F V)} (hℋ : IsHyperbolicQuadric ℋ) :
    ℋ.ncard = (Nat.card F + 1) ^ 2 := by
  obtain ⟨e, rfl⟩ := isHyperbolicQuadric_iff_exists_linearEquiv_kleinQuadric.mp hℋ
  rw [Set.ncard_image_of_injective _ (mapEquiv e.symm).injective, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (QuadraticForm.kleinSegreEquiv F), Nat.card_prod,
    card_of_finrank_two F (Fin 2 → F) (Module.finrank_fin_fun F), sq]

/-- Over a finite field `F`, the family of projective lines contained in a hyperbolic quadric
`ℋ ⊆ ℙ F V` is finite of cardinality `2 * (Nat.card F + 1)`. -/
theorem IsHyperbolicQuadric.ncard_lines_eq {ℋ : Set (ℙ F V)} (hℋ : IsHyperbolicQuadric ℋ) :
    {l : Subspace F V | Module.finrank F l.submodule = 2 ∧ (l : Set (ℙ F V)) ⊆ ℋ}.Finite ∧
    {l : Subspace F V | Module.finrank F l.submodule = 2 ∧ (l : Set (ℙ F V)) ⊆ ℋ}.ncard =
      2 * (Nat.card F + 1) := by
  obtain ⟨e, rfl⟩ := isHyperbolicQuadric_iff_exists_linearEquiv_kleinQuadric.mp hℋ
  rw [lines_in_image_mapEquiv]
  let L₀ : Set (Subspace F (Fin 4 → F)) := {l | Module.finrank F l.submodule = 2 ∧
    (l : Set (ℙ F (Fin 4 → F))) ⊆ projectiveQuadric (QuadraticForm.kleinQuadric F)}
  have : Finite L₀ := Finite.of_equiv _ (kleinRulingEquiv F)
  refine ⟨(Set.toFinite L₀).image _, ?_⟩
  rw [Set.ncard_image_of_injective _ (subspaceMapEquiv e.symm).injective, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (kleinRulingEquiv F).symm).trans (by
    rw [Nat.card_sum, card_of_finrank_two F (Fin 2 → F) (Module.finrank_fin_fun F), two_mul])

end FiniteHyperbolicQuadric

/-! ### 3. Projective generalized quadrangles and Payne–Thas characterizations -/

section ProjectiveGQ

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A pair `(P, L)` with `P ⊆ ℙ K V` and `L ⊆ Subspace K V` is a *projective generalized
quadrangle* of order `(s, t)` if `s, t > 0`, `P.Nonempty`, `L` consists of projective lines whose
union is `P`, and `(P, L)` satisfies axioms (Q1)–(Q3). -/
def IsProjectiveGQ (P : Set (ℙ K V)) (L : Set (Subspace K V)) (s t : ℕ) : Prop :=
  (0 < s ∧ 0 < t) ∧ P.Nonempty ∧ (∀ l ∈ L, Module.finrank K l.submodule = 2) ∧
    P = (⋃ l ∈ L, (l : Set (ℙ K V))) ∧
    ((∀ l ∈ L, (l : Set (ℙ K V)).Finite ∧ (l : Set (ℙ K V)).ncard = s + 1) ∧
      ∀ x ∈ P, {l ∈ L | x ∈ l}.Finite ∧ {l ∈ L | x ∈ l}.ncard = t + 1) ∧
    (∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → ((l₁ : Set (ℙ K V)) ∩ l₂).Subsingleton) ∧
    ∀ x ∈ P, ∀ l ∈ L, x ∉ l →
      ∃! m : Subspace K V, m ∈ L ∧ x ∈ m ∧ ((m : Set (ℙ K V)) ∩ l).Nonempty

/-- Definitional unfolding of `Projectivization.IsProjectiveGQ`. -/
theorem isProjectiveGQ_def (P : Set (ℙ K V)) (L : Set (Subspace K V)) (s t : ℕ) :
    IsProjectiveGQ P L s t =
      ((0 < s ∧ 0 < t) ∧ P.Nonempty ∧ (∀ l ∈ L, Module.finrank K l.submodule = 2) ∧
        P = (⋃ l ∈ L, (l : Set (ℙ K V))) ∧
        ((∀ l ∈ L, (l : Set (ℙ K V)).Finite ∧ (l : Set (ℙ K V)).ncard = s + 1) ∧
          ∀ x ∈ P, {l ∈ L | x ∈ l}.Finite ∧ {l ∈ L | x ∈ l}.ncard = t + 1) ∧
        (∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → ((l₁ : Set (ℙ K V)) ∩ l₂).Subsingleton) ∧
        ∀ x ∈ P, ∀ l ∈ L, x ∉ l →
          ∃! m : Subspace K V, m ∈ L ∧ x ∈ m ∧ ((m : Set (ℙ K V)) ∩ l).Nonempty) := rfl

theorem isProjectiveGQ_iff {P : Set (ℙ K V)} {L : Set (Subspace K V)} {s t : ℕ} :
    IsProjectiveGQ P L s t ↔
      (0 < s ∧ 0 < t) ∧ P.Nonempty ∧ (∀ l ∈ L, Module.finrank K l.submodule = 2) ∧
        P = (⋃ l ∈ L, (l : Set (ℙ K V))) ∧
        ((∀ l ∈ L, (l : Set (ℙ K V)).Finite ∧ (l : Set (ℙ K V)).ncard = s + 1) ∧
          ∀ x ∈ P, {l ∈ L | x ∈ l}.Finite ∧ {l ∈ L | x ∈ l}.ncard = t + 1) ∧
        (∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → ((l₁ : Set (ℙ K V)) ∩ l₂).Subsingleton) ∧
        ∀ x ∈ P, ∀ l ∈ L, x ∉ l →
          ∃! m : Subspace K V, m ∈ L ∧ x ∈ m ∧ ((m : Set (ℙ K V)) ∩ l).Nonempty := Iff.rfl

private lemma ncard_biUnion_eq_mul {α β : Type*} {S : Set α} (hS : S.Finite) (G : α → Set β)
    (k : ℕ) (hG : ∀ a ∈ S, (G a).Finite ∧ (G a).ncard = k) (hdisj : S.PairwiseDisjoint G) :
    (⋃ a ∈ S, G a).Finite ∧ (⋃ a ∈ S, G a).ncard = S.ncard * k := by
  classical
  have hU : (⋃ a ∈ S, G a).Finite := hS.biUnion fun a ha ↦ (hG a ha).1
  let f : α → Finset β := fun a ↦ if ha : a ∈ S then (hG a ha).1.toFinset else ∅
  have heq : hU.toFinset = hS.toFinset.biUnion f := by
    ext b; simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, f]
    exact ⟨fun ⟨a, ha, hb⟩ ↦ ⟨a, ha, by simp [ha, hb]⟩,
      fun ⟨a, ha, hb⟩ ↦ ⟨a, ha, by simpa [ha] using hb⟩⟩
  have hd : (hS.toFinset : Set α).PairwiseDisjoint f := fun a₁ ha₁ a₂ ha₂ hne ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ha₁ ha₂
    change Disjoint (f a₁) (f a₂); rw [← Finset.disjoint_coe]
    simpa [f, ha₁, ha₂] using hdisj ha₁ ha₂ hne
  have hc : ∀ a ∈ hS.toFinset, (f a).card = k := fun a ha ↦ by
    rw [Set.Finite.mem_toFinset] at ha
    simpa [f, ha, ← Set.ncard_eq_toFinset_card _ (hG a ha).1] using (hG a ha).2
  refine ⟨hU, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hU, heq, Finset.card_biUnion hd, Finset.sum_congr rfl hc,
    Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hS]

private lemma finite_and_ncard_points_of_isProjectiveGQ {P : Set (ℙ K V)}
    {L : Set (Subspace K V)} {s t : ℕ} (h : IsProjectiveGQ P L s t) :
    P.Finite ∧ P.ncard = (s + 1) * (s * t + 1) := by
  obtain ⟨_, ⟨p₀, hp₀⟩, _, hP_union, ⟨hQ1_line, hQ1_pt⟩, hQ2, hQ3⟩ := h
  obtain ⟨l₀, hl₀L, _⟩ := Set.mem_iUnion₂.mp (hP_union ▸ hp₀)
  have hl₀_sub : (l₀ : Set (ℙ K V)) ⊆ P := by rw [hP_union]; exact Set.subset_biUnion_of_mem hl₀L
  obtain ⟨hl₀_fin, hl₀_card⟩ := hQ1_line l₀ hl₀L
  let M : ℙ K V → Set (Subspace K V) := fun y ↦ {m ∈ L | y ∈ m} \ {l₀}
  let R : ℙ K V → Set (ℙ K V) := fun y ↦ ⋃ m ∈ M y, ((m : Set (ℙ K V)) \ {y})
  have hR : ∀ y ∈ (l₀ : Set (ℙ K V)), (R y).Finite ∧ (R y).ncard = t * s := fun y hy ↦ by
    obtain ⟨hfM, hcM⟩ := hQ1_pt y (hl₀_sub hy)
    have hMy_card : (M y).ncard = t := by
      have hm : l₀ ∈ {m ∈ L | y ∈ m} := ⟨hl₀L, hy⟩
      rw [Set.ncard_sdiff_singleton_of_mem hm, hcM]; omega
    have hMy_fin : (M y).Finite := hfM.sdiff
    obtain ⟨hR_fin, hR_card⟩ := ncard_biUnion_eq_mul hMy_fin (fun m ↦ (m : Set (ℙ K V)) \ {y}) s
      (fun m hm ↦ ⟨(hQ1_line m hm.1.1).1.sdiff, by
        rw [Set.ncard_sdiff_singleton_of_mem hm.1.2, (hQ1_line m hm.1.1).2]; omega⟩)
      (fun m₁ hm₁ m₂ hm₂ hne ↦ Set.disjoint_left.mpr fun x ⟨hxm₁, hxy⟩ ⟨hxm₂, _⟩ ↦
        hxy (hQ2 m₁ hm₁.1.1 m₂ hm₂.1.1 hne ⟨hxm₁, hxm₂⟩ ⟨hm₁.1.2, hm₂.1.2⟩))
    exact ⟨hR_fin, hMy_card ▸ hR_card⟩
  have hdiff_eq : P \ (l₀ : Set (ℙ K V)) = ⋃ y ∈ (l₀ : Set (ℙ K V)), R y := by
    ext x; simp only [R, Set.mem_sdiff, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨hxP, hxl₀⟩ ↦ ?_, ?_⟩
    · obtain ⟨m, ⟨hmL, hxm, y, hyl⟩, -⟩ := hQ3 x hxP l₀ hl₀L hxl₀
      exact ⟨y, hyl.2, m, ⟨⟨hmL, hyl.1⟩, fun heq ↦ hxl₀ (heq ▸ hxm)⟩, hxm,
        fun heq ↦ hxl₀ (heq ▸ hyl.2)⟩
    · rintro ⟨y, hyl₀, m, ⟨⟨hmL, hym⟩, hm_ne⟩, hxm, hxy⟩
      exact ⟨by rw [hP_union]; exact Set.mem_biUnion hmL hxm,
        fun hxl₀ ↦ hxy (hQ2 m hmL l₀ hl₀L hm_ne ⟨hxm, hxl₀⟩ ⟨hym, hyl₀⟩)⟩
  obtain ⟨hU_fin, hU_card⟩ := ncard_biUnion_eq_mul hl₀_fin R (t * s) hR
    (fun y₁ hy₁ y₂ hy₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨m₁, ⟨⟨hm₁L, hy₁m₁⟩, hm₁_ne⟩, hx₁m₁, hxy₁⟩ := Set.mem_iUnion₂.mp hx₁
      obtain ⟨m₂, ⟨⟨hm₂L, hy₂m₂⟩, -⟩, hx₁m₂, -⟩ := Set.mem_iUnion₂.mp hx₂
      have hx_not : x ∉ (l₀ : Set (ℙ K V)) := fun hxl₀ ↦
        hxy₁ (hQ2 m₁ hm₁L l₀ hl₀L hm₁_ne ⟨hx₁m₁, hxl₀⟩ ⟨hy₁m₁, hy₁⟩)
      obtain ⟨_, _, huniq⟩ := hQ3 x (by rw [hP_union]; exact Set.mem_biUnion hm₁L hx₁m₁)
        l₀ hl₀L hx_not
      have hm_eq : m₁ = m₂ := (huniq m₁ ⟨hm₁L, hx₁m₁, y₁, hy₁m₁, hy₁⟩).trans
        (huniq m₂ ⟨hm₂L, hx₁m₂, y₂, hy₂m₂, hy₂⟩).symm
      subst hm_eq; exact hne (hQ2 m₁ hm₁L l₀ hl₀L hm₁_ne ⟨hy₁m₁, hy₁⟩ ⟨hy₂m₂, hy₂⟩))
  have hP_fin : P.Finite :=
    (Set.union_sdiff_cancel hl₀_sub).symm ▸ hl₀_fin.union (hdiff_eq ▸ hU_fin)
  refine ⟨hP_fin, ?_⟩
  have hsum := Set.ncard_sdiff_add_ncard_of_subset hl₀_sub hP_fin
  rw [hdiff_eq, hU_card, hl₀_card] at hsum; linarith

/-- Every projective generalized quadrangle `(P, L)` has a finite point set `P`. -/
theorem IsProjectiveGQ.finite_points {P : Set (ℙ K V)} {L : Set (Subspace K V)} {s t : ℕ}
    (h : IsProjectiveGQ P L s t) : P.Finite := (finite_and_ncard_points_of_isProjectiveGQ h).1

/-- Point-counting formula for a projective generalized quadrangle of order `(s, t)`. -/
theorem IsProjectiveGQ.ncard_points_eq {P : Set (ℙ K V)} {L : Set (Subspace K V)} {s t : ℕ}
    (h : IsProjectiveGQ P L s t) : P.ncard = (s + 1) * (s * t + 1) :=
  (finite_and_ncard_points_of_isProjectiveGQ h).2

/-- Every projective generalized quadrangle `(P, L)` has a finite line set `L`. -/
theorem IsProjectiveGQ.finite_lines {P : Set (ℙ K V)} {L : Set (Subspace K V)} {s t : ℕ}
    (h : IsProjectiveGQ P L s t) : L.Finite := by
  have hcov : L = ⋃ x ∈ P, {l ∈ L | x ∈ l} := by
    ext l; simp only [Set.mem_iUnion, Set.mem_sep_iff, exists_prop]
    refine ⟨fun hl ↦ ?_, fun ⟨_, _, hl, _⟩ ↦ hl⟩
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := (l : Set (ℙ K V)))
      (by rw [(h.2.2.2.2.1.1 l hl).2]; omega)
    exact ⟨x, by rw [h.2.2.2.1]; exact Set.mem_biUnion hl hx, hl, hx⟩
  rw [hcov]; exact h.finite_points.biUnion fun x hx ↦ (h.2.2.2.2.1.2 x hx).1

/-- Line-counting formula for a projective generalized quadrangle of order `(s, t)`. -/
theorem IsProjectiveGQ.ncard_lines_eq {P : Set (ℙ K V)} {L : Set (Subspace K V)} {s t : ℕ}
    (h : IsProjectiveGQ P L s t) : L.ncard = (t + 1) * (s * t + 1) := by
  classical
  let PF := h.finite_points.toFinset; let LF := h.finite_lines.toFinset
  have hrow : (∑ x ∈ PF, ∑ l ∈ LF, if x ∈ l then (1 : ℕ) else 0) = P.ncard * (t + 1) := by
    have hx_sum : ∀ x ∈ PF, (∑ l ∈ LF, if x ∈ l then (1 : ℕ) else 0) = t + 1 := fun x hx ↦ by
      obtain ⟨hf, hc⟩ := h.2.2.2.2.1.2 x (h.finite_points.mem_toFinset.mp hx)
      have hfilt : LF.filter (fun l ↦ x ∈ l) = hf.toFinset := by ext l; simp [LF]
      rw [← Finset.card_filter, hfilt, ← Set.ncard_eq_toFinset_card _ hf, hc]
    rw [Finset.sum_congr rfl hx_sum, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ h.finite_points]
  have hcol : (∑ l ∈ LF, ∑ x ∈ PF, if x ∈ l then (1 : ℕ) else 0) = L.ncard * (s + 1) := by
    have hl_sum : ∀ l ∈ LF, (∑ x ∈ PF, if x ∈ l then (1 : ℕ) else 0) = s + 1 := fun l hl ↦ by
      have hlL : l ∈ L := h.finite_lines.mem_toFinset.mp hl
      obtain ⟨hf, hc⟩ := h.2.2.2.2.1.1 l hlL
      have hsub : (l : Set (ℙ K V)) ⊆ P := by rw [h.2.2.2.1]; exact Set.subset_biUnion_of_mem hlL
      have hfilt : PF.filter (fun x ↦ x ∈ l) = hf.toFinset := by
        ext x; simp only [PF, Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe]
        exact ⟨fun ⟨_, hxl⟩ ↦ hxl, fun hxl ↦ ⟨hsub hxl, hxl⟩⟩
      rw [← Finset.card_filter, hfilt, ← Set.ncard_eq_toFinset_card _ hf, hc]
    rw [Finset.sum_congr rfl hl_sum, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ h.finite_lines]
  exact Nat.eq_of_mul_eq_mul_right (by omega)
    (by rw [← hcol, Finset.sum_comm, hrow, h.ncard_points_eq]; ring :
      L.ncard * (s + 1) = ((t + 1) * (s * t + 1)) * (s + 1))

private lemma subsingleton_inter_of_finrank_eq_two {l₁ l₂ : Subspace K V}
    (h₁ : Module.finrank K l₁.submodule = 2) (h₂ : Module.finrank K l₂.submodule = 2)
    (hne : l₁ ≠ l₂) : ((l₁ : Set (ℙ K V)) ∩ l₂).Subsingleton := fun x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ ↦ by
  by_contra hxy; exact hne ((eq_joinLine_of_finrank_eq_two h₁ hx₁ hy₁ hxy).symm.trans
    (eq_joinLine_of_finrank_eq_two h₂ hx₂ hy₂ hxy))

private lemma existsUnique_second_line {P : Set (ℙ K V)} {L : Set (Subspace K V)} {s : ℕ}
    (h : IsProjectiveGQ P L s 1) {x : ℙ K V} (hx : x ∈ P) {l : Subspace K V}
    (hl : l ∈ L) (hxl : x ∈ l) : ∃! m : Subspace K V, m ∈ L ∧ x ∈ m ∧ m ≠ l := by
  obtain ⟨_, hc⟩ := h.2.2.2.2.1.2 x hx
  have hmem : l ∈ {m ∈ L | x ∈ m} := ⟨hl, hxl⟩
  obtain ⟨m₀, hm₀⟩ := Set.ncard_eq_one.mp
    (show ({m ∈ L | x ∈ m} \ {l}).ncard = 1 by rw [Set.ncard_sdiff_singleton_of_mem hmem, hc])
  have hm₀_in : m₀ ∈ {m ∈ L | x ∈ m} \ {l} := hm₀.symm ▸ Set.mem_singleton m₀
  refine ⟨m₀, ⟨hm₀_in.1.1, hm₀_in.1.2, hm₀_in.2⟩, fun m ⟨hmL, hxm, hne⟩ ↦ ?_⟩
  have hm_in : m ∈ {m' ∈ L | x ∈ m'} \ {l} := ⟨⟨hmL, hxm⟩, hne⟩
  rwa [hm₀, Set.mem_singleton_iff] at hm_in

private lemma disjoint_second_lines {P : Set (ℙ K V)} {L : Set (Subspace K V)} {s : ℕ}
    (h : IsProjectiveGQ P L s 1) {l₀ m₁ m₂ : Subspace K V} (hl₀ : l₀ ∈ L)
    {x₁ x₂ : ℙ K V} (hx₁ : x₁ ∈ l₀) (hx₂ : x₂ ∈ l₀) (hx₁₂ : x₁ ≠ x₂)
    (hm₁ : m₁ ∈ L) (hx₁m₁ : x₁ ∈ m₁) (hm₁_ne : m₁ ≠ l₀)
    (hm₂ : m₂ ∈ L) (hx₂m₂ : x₂ ∈ m₂) (hm₂_ne : m₂ ≠ l₀) :
    Disjoint (m₁ : Set (ℙ K V)) m₂ ∧ Disjoint m₁.submodule m₂.submodule := by
  have hx₂_not : x₂ ∉ m₁ := fun hx₂m₁ ↦
    hx₁₂ (h.2.2.2.2.2.1 m₁ hm₁ l₀ hl₀ hm₁_ne ⟨hx₁m₁, hx₁⟩ ⟨hx₂m₁, hx₂⟩)
  have hx₂P : x₂ ∈ P := by rw [h.2.2.2.1]; exact Set.mem_biUnion hl₀ hx₂
  have hdisj_set : Disjoint (m₁ : Set (ℙ K V)) m₂ := Set.disjoint_left.mpr fun z hzm₁ hzm₂ ↦ by
    obtain ⟨_, _, huniq⟩ := h.2.2.2.2.2.2 x₂ hx₂P m₁ hm₁ hx₂_not
    exact hm₂_ne ((huniq m₂ ⟨hm₂, hx₂m₂, z, hzm₂, hzm₁⟩).trans
      (huniq l₀ ⟨hl₀, hx₂, x₁, hx₁, hx₁m₁⟩).symm)
  exact ⟨hdisj_set, Subspace.inf_eq_bot_iff_disjoint_submodule.mp
    (Subspace.coe_inter_eq_empty_iff.mp (Set.disjoint_iff_inter_eq_empty.mp hdisj_set))⟩

private lemma isProjectiveGQ_image_mapEquiv (e : V ≃ₗ[K] W) {P : Set (ℙ K V)}
    {L : Set (Subspace K V)} {s t : ℕ} (h : IsProjectiveGQ P L s t) :
    IsProjectiveGQ (mapEquiv e '' P) (subspaceMapEquiv e '' L) s t := by
  obtain ⟨hst, hne, hdim, hP_union, ⟨hQ1_l, hQ1_p⟩, _, hQ3⟩ := h
  refine ⟨hst, hne.image _, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨l, hl, rfl⟩; exact (finrank_subspaceMapEquiv e l).trans (hdim l hl)
  · ext q; obtain ⟨p, rfl⟩ := (mapEquiv e).surjective q
    rw [Set.mem_image_equiv, Equiv.symm_apply_apply, hP_union]
    simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe]
    exact ⟨fun ⟨l, hl, hpl⟩ ↦ ⟨subspaceMapEquiv e l, ⟨l, hl, rfl⟩,
        (mem_subspaceMapEquiv_iff e).mpr hpl⟩,
      fun ⟨_, ⟨l, hl, rfl⟩, hpl⟩ ↦ ⟨l, hl, (mem_subspaceMapEquiv_iff e).mp hpl⟩⟩
  · rintro _ ⟨l, hl, rfl⟩; rw [coe_subspaceMapEquiv]; exact ⟨(hQ1_l l hl).1.image _, by
      rw [Set.ncard_image_of_injective _ (mapEquiv e).injective, (hQ1_l l hl).2]⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hset : {m ∈ subspaceMapEquiv e '' L | mapEquiv e p ∈ m} =
        subspaceMapEquiv e '' {l ∈ L | p ∈ l} := by
      ext m; refine ⟨fun ⟨⟨l, hl, hlm⟩, hpm⟩ ↦ ?_, fun ⟨l, ⟨hl, hpl⟩, hlm⟩ ↦ ?_⟩
      · subst hlm; exact ⟨l, ⟨hl, (mem_subspaceMapEquiv_iff e).mp hpm⟩, rfl⟩
      · subst hlm; exact ⟨⟨l, hl, rfl⟩, (mem_subspaceMapEquiv_iff e).mpr hpl⟩
    rw [hset]; exact ⟨(hQ1_p p hp).1.image _, by
      rw [Set.ncard_image_of_injective _ (subspaceMapEquiv e).injective, (hQ1_p p hp).2]⟩
  · rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ hne
    exact subsingleton_inter_of_finrank_eq_two
      ((finrank_subspaceMapEquiv e l₁).trans (hdim l₁ hl₁))
      ((finrank_subspaceMapEquiv e l₂).trans (hdim l₂ hl₂)) hne
  · rintro _ ⟨x, hxP, rfl⟩ _ ⟨l, hlL, rfl⟩ hx_not
    obtain ⟨m, ⟨hmL, hxm, y, hym, hyl⟩, huniq⟩ :=
      hQ3 x hxP l hlL (fun hxl ↦ hx_not ((mem_subspaceMapEquiv_iff e).mpr hxl))
    refine ⟨subspaceMapEquiv e m, ⟨⟨m, hmL, rfl⟩, (mem_subspaceMapEquiv_iff e).mpr hxm,
      mapEquiv e y, (mem_subspaceMapEquiv_iff e).mpr hym,
      (mem_subspaceMapEquiv_iff e).mpr hyl⟩, ?_⟩
    rintro _ ⟨⟨m', hm'L, rfl⟩, hxm', z, hzm', hzl⟩
    obtain ⟨w, rfl⟩ := (mapEquiv e).surjective z
    exact congrArg (subspaceMapEquiv e) <| huniq m' ⟨hm'L, (mem_subspaceMapEquiv_iff e).mp hxm', w,
      (mem_subspaceMapEquiv_iff e).mp hzm', (mem_subspaceMapEquiv_iff e).mp hzl⟩

end ProjectiveGQ

section FiniteGQAndPayneThas

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private lemma isProjectiveGQ_kleinQuadric :
    IsProjectiveGQ (projectiveQuadric (QuadraticForm.kleinQuadric F))
      {l : Subspace F (Fin 4 → F) | Module.finrank F l.submodule = 2 ∧
        (l : Set (ℙ F (Fin 4 → F))) ⊆ projectiveQuadric (QuadraticForm.kleinQuadric F)}
      (Nat.card F) 1 := by
  let ℋ₀ := projectiveQuadric (QuadraticForm.kleinQuadric F)
  let L₀ : Set (Subspace F (Fin 4 → F)) :=
    {l | Module.finrank F l.submodule = 2 ∧ (l : Set (ℙ F (Fin 4 → F))) ⊆ ℋ₀}
  have hq : 1 < Nat.card F := Finite.one_lt_card
  let p₀ : ℙ F (Fin 2 → F) := mk F ![(1 : F), 0] (fun h ↦ one_ne_zero (congrFun h 0))
  have hL : ∀ p, kleinLeftRuling p ∈ L₀ := fun p ↦ ⟨finrank_submodule_kleinLeftRuling p, by
    rw [coe_kleinLeftRuling]; rintro _ ⟨q, rfl⟩
    exact QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric (p, q)⟩
  have hR : ∀ q, kleinRightRuling q ∈ L₀ := fun q ↦ ⟨finrank_submodule_kleinRightRuling q, by
    rw [coe_kleinRightRuling]; rintro _ ⟨p, rfl⟩
    exact QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric (p, q)⟩
  refine ⟨⟨by omega, Nat.zero_lt_one⟩, ⟨QuadraticForm.kleinSegreEmbedding F (p₀, p₀),
    QuadraticForm.kleinSegreEmbedding_mem_projectiveQuadric _⟩, fun _ hl ↦ hl.1, ?_, ⟨?_, ?_⟩,
    fun _ hl₁ _ hl₂ hne ↦ subsingleton_inter_of_finrank_eq_two hl₁.1 hl₂.1 hne, ?_⟩
  · refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.iUnion₂_subset fun _ hl ↦ hl.2)
    obtain ⟨⟨p, q⟩, rfl⟩ : z ∈ Set.range (QuadraticForm.kleinSegreEmbedding F) := by
      rwa [QuadraticForm.range_kleinSegreEmbedding]
    exact Set.mem_biUnion (hL p) ((mem_kleinLeftRuling_iff p p q).mpr rfl)
  · intro (l : Subspace F (Fin 4 → F)) hl; refine ⟨Set.toFinite _, ?_⟩
    rw [← Nat.card_coe_set_eq]; change Nat.card l = Nat.card F + 1
    rw [← Nat.card_congr (Subspace.equivProjectivizationSubmodule l),
      card_of_finrank_two F l.submodule hl.1]
  · intro x hx
    have hset : {l ∈ L₀ | x ∈ l} = {l : Subspace F (Fin 4 → F) |
        Module.finrank F l.submodule = 2 ∧ (l : Set _) ⊆ ℋ₀ ∧ x ∈ l} := by
      ext l; simp [L₀, and_assoc]
    rw [hset]; exact (isHyperbolicQuadric_kleinQuadric F).ncard_lines_through_eq hx
  · intro x hx l hl hxl
    obtain ⟨⟨p, q⟩, rfl⟩ : x ∈ Set.range (QuadraticForm.kleinSegreEmbedding F) := by
      rwa [QuadraticForm.range_kleinSegreEmbedding]
    obtain ⟨s, hs⟩ := (kleinRulingEquiv F).surjective ⟨l, hl⟩
    have hl_eq := (congrArg Subtype.val hs).symm
    rcases s with p₁ | q₁
    · dsimp only [kleinRulingEquiv, Equiv.ofBijective_apply, Sum.elim_inl] at hl_eq; subst hl_eq
      have hpp₁ : p ≠ p₁ := fun heq ↦ hxl ((mem_kleinLeftRuling_iff p₁ p q).mpr heq)
      refine ⟨kleinRightRuling q, ⟨hR q, (mem_kleinRightRuling_iff q p q).mpr rfl,
        QuadraticForm.kleinSegreEmbedding F (p₁, q), (mem_kleinRightRuling_iff q p₁ q).mpr rfl,
        (mem_kleinLeftRuling_iff p₁ p₁ q).mpr rfl⟩, fun m ⟨hmL, hxm, z, hzm, hzl⟩ ↦ ?_⟩
      rcases (show m ∈ ({kleinLeftRuling p, kleinRightRuling q} : Set _) by
        rw [← klein_lines_through_eq p q]; exact ⟨hmL.1, hmL.2, hxm⟩) with rfl | rfl
      · obtain ⟨q', rfl⟩ : z ∈ Set.range (fun q' ↦
            QuadraticForm.kleinSegreEmbedding F (p, q')) := by rwa [← coe_kleinLeftRuling]
        exact absurd ((mem_kleinLeftRuling_iff p₁ p q').mp hzl) hpp₁
      · rfl
    · dsimp only [kleinRulingEquiv, Equiv.ofBijective_apply, Sum.elim_inr] at hl_eq; subst hl_eq
      have hqq₁ : q ≠ q₁ := fun heq ↦ hxl ((mem_kleinRightRuling_iff q₁ p q).mpr heq)
      refine ⟨kleinLeftRuling p, ⟨hL p, (mem_kleinLeftRuling_iff p p q).mpr rfl,
        QuadraticForm.kleinSegreEmbedding F (p, q₁), (mem_kleinLeftRuling_iff p p q₁).mpr rfl,
        (mem_kleinRightRuling_iff q₁ p q₁).mpr rfl⟩, fun m ⟨hmL, hxm, z, hzm, hzl⟩ ↦ ?_⟩
      rcases (show m ∈ ({kleinLeftRuling p, kleinRightRuling q} : Set _) by
        rw [← klein_lines_through_eq p q]; exact ⟨hmL.1, hmL.2, hxm⟩) with rfl | rfl
      · rfl
      · obtain ⟨p', rfl⟩ : z ∈ Set.range (fun p' ↦
            QuadraticForm.kleinSegreEmbedding F (p', q)) := by rwa [← coe_kleinRightRuling]
        exact absurd ((mem_kleinRightRuling_iff q₁ p' q).mp hzl) hqq₁

/-- Over a finite field `F`, the points and projective lines contained in any hyperbolic quadric
`ℋ ⊆ ℙ F V` form a projective generalized quadrangle of order `(Nat.card F, 1)`. -/
theorem IsHyperbolicQuadric.isProjectiveGQ {ℋ : Set (ℙ F V)} (hℋ : IsHyperbolicQuadric ℋ) :
    IsProjectiveGQ ℋ
      {l : Subspace F V | Module.finrank F l.submodule = 2 ∧ (l : Set (ℙ F V)) ⊆ ℋ}
      (Nat.card F) 1 := by
  obtain ⟨e, rfl⟩ := isHyperbolicQuadric_iff_exists_linearEquiv_kleinQuadric.mp hℋ
  rw [lines_in_image_mapEquiv]
  exact isProjectiveGQ_image_mapEquiv e.symm isProjectiveGQ_kleinQuadric

private def interleaveEquiv : ((Fin 2 → F) × (Fin 2 → F)) ≃ₗ[F] (Fin 4 → F) where
  toFun p := ![p.1 0, p.2 0, p.1 1, p.2 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun x := (![x 0, x 2], ![x 1, x 3])
  left_inv p := by ext i <;> fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl

private lemma exists_coord_equiv_of_isProjectiveGQ (hV : Module.finrank F V = 4)
    {P : Set (ℙ F V)} {L : Set (Subspace F V)} (h : IsProjectiveGQ P L (Nat.card F) 1) :
    ∃ (B₀ B₁ B₂ : Subspace F V) (e₂₂ : V ≃ₗ[F] ((Fin 2 → F) × (Fin 2 → F))),
      B₀ ∈ L ∧ B₁ ∈ L ∧ B₂ ∈ L ∧ Disjoint (B₀ : Set (ℙ F V)) B₁ ∧ Disjoint (B₀ : Set (ℙ F V)) B₂ ∧
      (∀ v ∈ B₀.submodule, (e₂₂ v).2 = 0) ∧
      (∀ v ∈ B₁.submodule, (e₂₂ v).1 = 0) ∧
      ∀ v ∈ B₂.submodule, (e₂₂ v).1 = (e₂₂ v).2 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨p₀, hp₀⟩ := h.2.1; obtain ⟨A₀, hA₀L, _⟩ := Set.mem_iUnion₂.mp (h.2.2.2.1 ▸ hp₀)
  obtain ⟨hA₀_fin, hA₀_card⟩ := h.2.2.2.2.1.1 A₀ hA₀L
  obtain ⟨q₀, hq₀, q₁, hq₁, q₂, hq₂, h01, h02, h12⟩ :=
    (Set.two_lt_ncard hA₀_fin).mp (by omega : 2 < (A₀ : Set (ℙ F V)).ncard)
  have hqP : ∀ {x : ℙ F V}, x ∈ A₀ → x ∈ P := fun hx ↦ by
    rw [h.2.2.2.1]; exact Set.mem_biUnion hA₀L hx
  obtain ⟨B₀, ⟨hB₀L, hq₀B₀, hB₀_ne⟩, -⟩ := existsUnique_second_line h (hqP hq₀) hA₀L hq₀
  obtain ⟨B₁, ⟨hB₁L, hq₁B₁, hB₁_ne⟩, -⟩ := existsUnique_second_line h (hqP hq₁) hA₀L hq₁
  obtain ⟨B₂, ⟨hB₂L, hq₂B₂, hB₂_ne⟩, -⟩ := existsUnique_second_line h (hqP hq₂) hA₀L hq₂
  obtain ⟨hdisj01_set, hdisj01⟩ :=
    disjoint_second_lines h hA₀L hq₀ hq₁ h01 hB₀L hq₀B₀ hB₀_ne hB₁L hq₁B₁ hB₁_ne
  obtain ⟨hdisj02_set, hdisj02⟩ :=
    disjoint_second_lines h hA₀L hq₀ hq₂ h02 hB₀L hq₀B₀ hB₀_ne hB₂L hq₂B₂ hB₂_ne
  obtain ⟨_, hdisj12⟩ :=
    disjoint_second_lines h hA₀L hq₁ hq₂ h12 hB₁L hq₁B₁ hB₁_ne hB₂L hq₂B₂ hB₂_ne
  have hdim0 := h.2.2.1 B₀ hB₀L; have hdim1 := h.2.2.1 B₁ hB₁L; have hdim2 := h.2.2.1 B₂ hB₂L
  have hCompl : IsCompl B₀.submodule B₁.submodule := ⟨hdisj01, codisjoint_iff.mpr <| by
    apply Submodule.eq_top_of_finrank_eq
    have hg := Submodule.finrank_sup_add_finrank_inf_eq B₀.submodule B₁.submodule
    rw [hdisj01.eq_bot, finrank_bot, add_zero, hdim0, hdim1] at hg; omega⟩
  let eProd := B₀.submodule.prodEquivOfIsCompl B₁.submodule hCompl
  let π₀ : B₂.submodule →ₗ[F] B₀.submodule :=
    (LinearMap.fst F _ _).comp (eProd.symm.toLinearMap.comp B₂.submodule.subtype)
  let π₁ : B₂.submodule →ₗ[F] B₁.submodule :=
    (LinearMap.snd F _ _).comp (eProd.symm.toLinearMap.comp B₂.submodule.subtype)
  have hsum_proj : ∀ w : B₂.submodule, (π₀ w : V) + (π₁ w : V) = (w : V) :=
    fun w ↦ eProd.apply_symm_apply w.val
  have hinj₀ : Function.Injective π₀ := by
    rw [injective_iff_map_eq_zero]; intro w hw
    have hs := hsum_proj w; rw [hw, Submodule.coe_zero, zero_add] at hs
    exact Subtype.ext (hdisj12.symm.le_bot ⟨w.property, hs ▸ (π₁ w).property⟩)
  have hinj₁ : Function.Injective π₁ := by
    rw [injective_iff_map_eq_zero]; intro w hw
    have hs := hsum_proj w; rw [hw, Submodule.coe_zero, add_zero] at hs
    exact Subtype.ext (hdisj02.symm.le_bot ⟨w.property, hs ▸ (π₀ w).property⟩)
  let φ₀ : B₂.submodule ≃ₗ[F] B₀.submodule := LinearEquiv.ofBijective π₀
    ⟨hinj₀, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim2.trans hdim0.symm)).mp hinj₀⟩
  let φ₁ : B₂.submodule ≃ₗ[F] B₁.submodule := LinearEquiv.ofBijective π₁
    ⟨hinj₁, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim2.trans hdim1.symm)).mp hinj₁⟩
  let b₀ : Module.Basis (Fin 2) F B₀.submodule := Module.finBasisOfFinrankEq F B₀.submodule hdim0
  let eR : (B₀.submodule × B₁.submodule) ≃ₗ[F] ((Fin 2 → F) × (Fin 2 → F)) :=
    b₀.equivFun.prodCongr (φ₁.symm.trans (φ₀.trans b₀.equivFun))
  refine ⟨B₀, B₁, B₂, eProd.symm.trans eR, hB₀L, hB₁L, hB₂L, hdisj01_set, hdisj02_set,
    fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [LinearEquiv.trans_apply,
      show eProd.symm v = (⟨v, hv⟩, 0) from
        B₀.submodule.prodEquivOfIsCompl_symm_apply_left B₁.submodule hCompl ⟨v, hv⟩]
    simp [eR]
  · rw [LinearEquiv.trans_apply,
      show eProd.symm v = (0, ⟨v, hv⟩) from
        B₀.submodule.prodEquivOfIsCompl_symm_apply_right B₁.submodule hCompl ⟨v, hv⟩]
    simp [eR]
  · rw [LinearEquiv.trans_apply]
    have hsym : eProd.symm v = (φ₀ ⟨v, hv⟩, φ₁ ⟨v, hv⟩) := rfl
    rw [hsym]; simp [eR]

/-- **Payne–Thas characterization of projective generalized quadrangles of order `(q, 1)`**:
over any finite field `F` (including characteristic `2`), if `(P, L)` is a projective generalized
quadrangle of order `(Nat.card F, 1)` in `ℙ F V` with `Module.finrank F V = 4`, then `P` is a
hyperbolic quadric and `L` is the complete family of projective lines contained in `P`. -/
theorem isHyperbolicQuadric_of_isProjectiveGQ (hV : Module.finrank F V = 4)
    {P : Set (ℙ F V)} {L : Set (Subspace F V)} (h : IsProjectiveGQ P L (Nat.card F) 1) :
    IsHyperbolicQuadric P ∧
      L = {l : Subspace F V | Module.finrank F l.submodule = 2 ∧ (l : Set (ℙ F V)) ⊆ P} := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  have : Finite V := Module.finite_of_finite F
  have hrep : ∀ {M : Subspace F V} {p : ℙ F V}, p ∈ M → p.rep ∈ M.submodule := fun {M p} hp ↦
    (Subspace.mem_submodule_iff M p.rep_ne_zero).mpr (p.mk_rep.symm ▸ hp)
  obtain ⟨B₀, B₁, B₂, e₂₂, hB₀L, hB₁L, hB₂L, hdisj01_set, hdisj02_set,
    he_B₀, he_B₁, he_B₂⟩ := exists_coord_equiv_of_isProjectiveGQ hV h
  let e : V ≃ₗ[F] (Fin 4 → F) := e₂₂.trans interleaveEquiv
  let Q : QuadraticForm F V := (QuadraticForm.kleinQuadric F).comp e.toLinearMap
  have hQ_apply : ∀ v : V, Q v = (e₂₂ v).1 0 * (e₂₂ v).2 1 - (e₂₂ v).2 0 * (e₂₂ v).1 1 :=
    fun _ ↦ rfl
  have hQ_hyp : IsHyperbolicQuadric (projectiveQuadric Q) :=
    isHyperbolicQuadric_iff_exists_linearEquiv_kleinQuadric.mpr
      ⟨e, projectiveQuadric_eq_image_of_isometry { e with map_app' := fun _ ↦ rfl }⟩
  have hP_sub : P ⊆ projectiveQuadric Q := fun z hzP ↦ by
    by_cases hzB₀ : z ∈ B₀
    · rw [mem_projectiveQuadric_iff_rep, hQ_apply, he_B₀ z.rep (hrep hzB₀)]; simp
    · obtain ⟨A, ⟨hAL, hzA, y, hyA, hyB₀⟩, -⟩ := h.2.2.2.2.2.2 z hzP B₀ hB₀L hzB₀
      have hA_ne : A ≠ B₀ := fun heq ↦ hzB₀ (heq ▸ hzA)
      have hyP : y ∈ P := by rw [h.2.2.2.1]; exact Set.mem_biUnion hB₀L hyB₀
      obtain ⟨A', _, hA'_uniq⟩ := existsUnique_second_line h hyP hB₀L hyB₀
      have hAA' : A = A' := hA'_uniq A ⟨hAL, hyA, hA_ne⟩
      have hA_meet : ∀ B ∈ L, Disjoint (B₀ : Set (ℙ F V)) B → ((A : Set (ℙ F V)) ∩ B).Nonempty :=
        fun B hBL hd ↦ by
          obtain ⟨m, ⟨hmL, hym, w, hwm, hwB⟩, -⟩ :=
            h.2.2.2.2.2.2 y hyP B hBL (Set.disjoint_left.mp hd hyB₀)
          exact ⟨w, ((hA'_uniq m ⟨hmL, hym,
            fun heq ↦ Set.disjoint_left.mp hd (heq ▸ hwm) hwB⟩).trans hAA'.symm) ▸ hwm, hwB⟩
      obtain ⟨z₁, hz₁A, hz₁B₁⟩ := hA_meet B₁ hB₁L hdisj01_set
      obtain ⟨z₂, hz₂A, hz₂B₂⟩ := hA_meet B₂ hB₂L hdisj02_set
      have hli01 : LinearIndependent F ![y.rep, z₁.rep] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hs := congrArg e₂₂ (show c 0 • y.rep + c 1 • z₁.rep = 0 by
          simpa [Fin.sum_univ_two] using hc)
        rw [map_zero, map_add, map_smul, map_smul] at hs
        have hfst : c 0 • (e₂₂ y.rep).1 = 0 := by
          simpa [he_B₁ z₁.rep (hrep hz₁B₁)] using congrArg Prod.fst hs
        have hsnd : c 1 • (e₂₂ z₁.rep).2 = 0 := by
          simpa [he_B₀ y.rep (hrep hyB₀)] using congrArg Prod.snd hs
        have hy1 : (e₂₂ y.rep).1 ≠ 0 := fun h0 ↦ y.rep_ne_zero <| e₂₂.injective <|
          (Prod.ext h0 (he_B₀ y.rep (hrep hyB₀))).trans (map_zero e₂₂).symm
        have hz1 : (e₂₂ z₁.rep).2 ≠ 0 := fun h0 ↦ z₁.rep_ne_zero <| e₂₂.injective <|
          (Prod.ext (he_B₁ z₁.rep (hrep hz₁B₁)) h0).trans (map_zero e₂₂).symm
        intro i; fin_cases i
        · exact (smul_eq_zero.mp hfst).resolve_right hy1
        · exact (smul_eq_zero.mp hsnd).resolve_right hz1
      have hA_span : A.submodule = Submodule.span F {y.rep, z₁.rep} :=
        (Submodule.eq_of_le_of_finrank_eq
          (by rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
              exact ⟨hrep hyA, hrep hz₁A⟩)
          ((finrank_span_pair_of_linearIndependent hli01).trans (h.2.2.1 A hAL).symm)).symm
      obtain ⟨μ₀, μ₁, hμ⟩ := Submodule.mem_span_pair.mp (hA_span ▸ hrep hz₂A)
      have hm := congrArg e₂₂ hμ; rw [map_add, map_smul, map_smul] at hm
      set a := (e₂₂ y.rep).1; set c := (e₂₂ z₁.rep).2; set r := (e₂₂ z₂.rep).1
      have hma : μ₀ • a = r := by
        simpa [a, r, he_B₁ z₁.rep (hrep hz₁B₁)] using congrArg Prod.fst hm
      have hmc : μ₁ • c = r := by
        simpa [c, r, he_B₀ y.rep (hrep hyB₀), ← he_B₂ z₂.rep (hrep hz₂B₂)] using
          congrArg Prod.snd hm
      have hr_ne : r ≠ 0 := fun hr0 ↦ z₂.rep_ne_zero <| e₂₂.injective <|
        (Prod.ext hr0 ((he_B₂ z₂.rep (hrep hz₂B₂)).symm.trans hr0)).trans (map_zero e₂₂).symm
      have hμ_ne : μ₀ * μ₁ ≠ 0 := mul_ne_zero
        (fun h0 ↦ hr_ne (by rw [← hma, h0, zero_smul]))
        (fun h1 ↦ hr_ne (by rw [← hmc, h1, zero_smul]))
      have ha0 : μ₀ * a 0 = r 0 := congrFun hma 0
      have ha1 : μ₀ * a 1 = r 1 := congrFun hma 1
      have hc0 : μ₁ * c 0 = r 0 := congrFun hmc 0
      have hc1 : μ₁ * c 1 = r 1 := congrFun hmc 1
      have hdet : a 0 * c 1 - c 0 * a 1 = 0 := (mul_eq_zero.mp (show
        (μ₀ * μ₁) * (a 0 * c 1 - c 0 * a 1) = 0 from calc
          (μ₀ * μ₁) * (a 0 * c 1 - c 0 * a 1)
              = (μ₀ * a 0) * (μ₁ * c 1) - (μ₁ * c 0) * (μ₀ * a 1) := by ring
            _ = r 0 * r 1 - r 0 * r 1 := by rw [ha0, hc1, hc0, ha1]
            _ = 0 := sub_self _)).resolve_left hμ_ne
      obtain ⟨ν₀, ν₁, hν⟩ := Submodule.mem_span_pair.mp (hA_span ▸ hrep hzA)
      rw [mem_projectiveQuadric_iff_rep, hQ_apply, ← hν]
      simp only [map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        he_B₀ y.rep (hrep hyB₀), he_B₁ z₁.rep (hrep hz₁B₁), smul_zero, add_zero, zero_add,
        Pi.smul_apply, smul_eq_mul]
      linear_combination (ν₀ * ν₁) * hdet
  have hP_eq : P = projectiveQuadric Q :=
    Set.eq_of_subset_of_ncard_le hP_sub (by rw [hQ_hyp.ncard_eq, h.ncard_points_eq, mul_one, sq])
  subst hP_eq
  refine ⟨hQ_hyp, Set.eq_of_subset_of_ncard_le
    (fun l hl ↦ ⟨h.2.2.1 l hl, by rw [h.2.2.2.1]; exact Set.subset_biUnion_of_mem hl⟩)
    ?_ hQ_hyp.ncard_lines_eq.1⟩
  rw [hQ_hyp.ncard_lines_eq.2, h.ncard_lines_eq, mul_one]

end FiniteGQAndPayneThas

/-! ### 4. Concrete witnesses on `Fin 4 → ZMod 2` -/

section ZModTwoWitnesses

/-- Positive witness in characteristic `2`:
`projectiveQuadric (QuadraticForm.kleinQuadric (ZMod 2))` is a hyperbolic quadric. -/
theorem isHyperbolicQuadric_kleinQuadric_zmod_two :
    IsHyperbolicQuadric (projectiveQuadric (QuadraticForm.kleinQuadric (ZMod 2))) :=
  isHyperbolicQuadric_kleinQuadric (ZMod 2)

/-- Negative witness in characteristic `2`: `Set.univ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))` is not a
hyperbolic quadric. -/
theorem not_isHyperbolicQuadric_univ_zmod_two :
    ¬ IsHyperbolicQuadric (Set.univ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) := by
  intro h
  have h9 : (Set.univ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))).ncard = 9 := by
    rw [h.ncard_eq, Nat.card_zmod]; norm_num
  have h15 : (Set.univ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))).ncard = 15 := by
    rw [Set.ncard_univ,
      card_of_finrank (ZMod 2) (Fin 4 → ZMod 2) (Module.finrank_fin_fun (ZMod 2)),
      Nat.card_zmod]; decide
  omega

/-- Concrete generalized quadrangle witness in characteristic `2`: the Klein quadric over `ZMod 2`
together with its ruling lines forms a `GQ(2, 1)` with `9` points and `6` lines. -/
theorem isProjectiveGQ_kleinQuadric_zmod_two :
    let ℋ := projectiveQuadric (QuadraticForm.kleinQuadric (ZMod 2))
    let L := {l : Subspace (ZMod 2) (Fin 4 → ZMod 2) |
      Module.finrank (ZMod 2) l.submodule = 2 ∧ (l : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ⊆ ℋ}
    IsProjectiveGQ ℋ L 2 1 ∧ ℋ.ncard = 9 ∧ L.ncard = 6 := by
  dsimp only
  have hGQ := (isHyperbolicQuadric_kleinQuadric (ZMod 2)).isProjectiveGQ
  rw [Nat.card_zmod] at hGQ
  exact ⟨hGQ, by simpa using hGQ.ncard_points_eq, by simpa using hGQ.ncard_lines_eq⟩

/-- Negative generalized quadrangle witness in characteristic `2`: `Set.univ` does not form a
`GQ(2, 1)` for any family of lines `L`. -/
theorem not_isProjectiveGQ_univ_zmod_two
    (L : Set (Subspace (ZMod 2) (Fin 4 → ZMod 2))) :
    ¬ IsProjectiveGQ (Set.univ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) L 2 1 := fun h ↦
  not_isHyperbolicQuadric_univ_zmod_two (isHyperbolicQuadric_of_isProjectiveGQ
    (Module.finrank_fin_fun (ZMod 2)) (by rwa [Nat.card_zmod])).1

end ZModTwoWitnesses

end Projectivization
