module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Hendrickson
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Henneberg
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.StressMatrix
public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Matroid.Representable
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Topology.MetricSpace.Congruence

import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generic Framework Configurations, Rigidity Matroids, and Complete-Graph Stress Rank

Generic ($\mathbb{Q}$-algebraically independent) Euclidean bar-and-joint configurations, symbolic
minor specialization of undirected rigidity rows, the generic $d$-rigidity matroid $\mathcal{R}_d$,
rigidity rank, independence, bridges, matroid connectivity, redundant $d$-rigidity, small-graph
($|\iota| \le d + 1$) generic global rigidity and unique zero stress, and maximal-rank PSD
equilibrium stresses on complete graphs ($|\iota| \ge d + 1$).

## Main declarations

* `EuclideanGeometry`: `areFrameworkCongruent_iff_congruent`, `isGloballyRigid_iff_congruent`,
  `IsGenericConfig`, `exists_isGenericConfig`, `IsGenericConfig.inGeneralPosition`,
  `IsGenericConfig.affineSpan_eq_top`, `IsGenericConfig.injective`,
  `not_isGenericConfig_of_apply_eq_ratCast`, `not_isGenericConfig_unitSquareConfig`,
  `linearIndepOn_undirectedRigidityRow_of_isGenericConfig`,
  `linearIndepOn_undirectedRigidityRow_iff_of_isGenericConfig`,
  `vectorMatroid_undirectedRigidityRow_eq_of_isGenericConfig`, `isEquilibriumStress_comp_iso_iff`,
  `stressMatrix_comp_iso`, `rank_stressMatrix_comp_iso`, `isGloballyRigid_iff_eq_top_of_card_le`,
  `isEquilibriumStress_iff_eq_zero_of_card_le`, `existsUnique_isEquilibriumStress_of_card_le`,
  `rank_stressMatrix_zero`, `exists_isEquilibriumStress_top_posSemidef_rank_stressMatrix`,
  `exists_isEquilibriumStress_top_rank_stressMatrix`.
* `SimpleGraph`: `rigidityMatroid`, `rigidityMatroid_eq_vectorMatroid`, `rigidityRank`,
  `rigidityRank_eq_finrank_range_of_isGenericConfig`,
  `finrank_range_asimowRothRigidityMap_le_rigidityRank`, `rigidityRank_add_choose_le`,
  `Iso.rigidityRank_eq`, `Iso.rigidityMatroidIso`, `Iso.isRigidityIndep_iff`,
  `Iso.isRigidityBridge_iff`, `Iso.isRigidityConnected_iff`,
  `isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig`,
  `finrank_equilibriumStressSubmodule_add_finrank_range_asimowRothRigidityMap`,
  `finrank_equilibriumStressSubmodule_add_rigidityRank_of_isGenericConfig`, `IsRigidityIndep`,
  `IsRigidityBridge`, `IsRigidityConnected`, `IsRedundantlyRigidGraph`,
  `isRigidityIndep_top_fin_three_two`, `not_isRigidityIndep_top_fin_four_two`,
  `isRigidityConnected_top_fin_four_two`, `not_isRigidityConnected_top_fin_three_two`.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace EuclideanGeometry

section MetricCongruence
variable {ι V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- Framework congruence in normed spaces coincides with metric congruence `Congruent`. -/
theorem areFrameworkCongruent_iff_congruent {p : ι → V} {q : ι → W} :
    AreFrameworkCongruent p q ↔ Congruent p q := by
  rw [areFrameworkCongruent_iff_dist_eq, congruent_iff_dist_eq]

/-- Metric characterization of `EuclideanGeometry.IsGloballyRigid` via `dist` and `Congruent`. -/
theorem isGloballyRigid_iff_congruent {G : SimpleGraph ι} {p : ι → V} :
    IsGloballyRigid G p ↔
      ∀ q : ι → V, (∀ ⦃u v : ι⦄, G.Adj u v → dist (p u) (p v) = dist (q u) (q v)) →
        Congruent p q := by
  simp_rw [isGloballyRigid_iff, areFrameworkEquivalent_iff_dist_eq,
    areFrameworkCongruent_iff_congruent]
end MetricCongruence

section GenericConfig

/-- A configuration $p \colon \iota \to \mathbb{R}^d$ is generic if the family of all coordinates
$(p(i)_k)_{(i, k) \in \iota \times \mathrm{Fin}\,d}$ is algebraically independent over
$\mathbb{Q}$. -/
def IsGenericConfig {ι : Type*} {d : ℕ} (p : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  AlgebraicIndependent ℚ (fun x : ι × Fin d ↦ p x.1 x.2)

/-- Definitional unfolding of `EuclideanGeometry.IsGenericConfig`. -/
theorem isGenericConfig_def {ι : Type*} {d : ℕ} (p : ι → EuclideanSpace ℝ (Fin d)) :
    IsGenericConfig p = AlgebraicIndependent ℚ (fun x : ι × Fin d ↦ p x.1 x.2) := rfl

/-- Unfolding characterization of `EuclideanGeometry.IsGenericConfig`. -/
@[grind =] theorem isGenericConfig_iff {ι : Type*} {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)} :
    IsGenericConfig p ↔ AlgebraicIndependent ℚ (fun x : ι × Fin d ↦ p x.1 x.2) := Iff.rfl

/-- Precomposing a generic configuration with an injective map preserves genericity. -/
theorem IsGenericConfig.comp_injective {ι ι' : Type*} {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericConfig p) {f : ι' → ι} (hf : Function.Injective f) :
    IsGenericConfig (p ∘ f) :=
  hp.comp (Prod.map f id) (hf.prodMap Function.injective_id)

/-- Genericity is invariant under vertex relabeling along an equivalence. -/
@[simp] theorem isGenericConfig_comp_equiv_iff {ι ι' : Type*} {d : ℕ} (e : ι' ≃ ι)
    (p : ι → EuclideanSpace ℝ (Fin d)) : IsGenericConfig (p ∘ e) ↔ IsGenericConfig p :=
  ⟨fun h ↦ by
    simpa [show (p ∘ e) ∘ e.symm = p from funext fun i ↦ congrArg p (e.apply_symm_apply i)] using
      h.comp_injective e.symm.injective, fun h ↦ h.comp_injective e.injective⟩

/-- Genericity is invariant under relabeling along a graph isomorphism. -/
@[simp] theorem isGenericConfig_comp_iso_iff {ι ι' : Type*} {d : ℕ} {G' : SimpleGraph ι'}
    {G : SimpleGraph ι} (σ : G' ≃g G) (p : ι → EuclideanSpace ℝ (Fin d)) :
    IsGenericConfig (p ∘ σ) ↔ IsGenericConfig p :=
  isGenericConfig_comp_equiv_iff σ.toEquiv p

/-- Every countable vertex set admits a generic configuration in $\mathbb{R}^d$. -/
theorem exists_isGenericConfig (ι : Type*) [Countable ι] (d : ℕ) :
    ∃ p : ι → EuclideanSpace ℝ (Fin d), IsGenericConfig p := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (A := ℝ)
  have hs_uncount : ¬ Countable s := fun _ ↦ by
    let K := Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))
    have hK_le : Cardinal.mk K ≤ Cardinal.aleph0 := by
      rw [Cardinal.mk_congr hs.1.aevalEquiv.toEquiv.symm]
      exact MvPolynomial.cardinalMk_le_max.trans
        (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
    have _ : Algebra.IsAlgebraic K ℝ := hs.isAlgebraic
    have hR_le : Cardinal.mk ℝ ≤ Cardinal.aleph0 :=
      (Algebra.IsAlgebraic.cardinalMk_le_max K ℝ).trans (max_le hK_le le_rfl)
    rw [Cardinal.mk_real] at hR_le
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hR_le
  have hinf : Infinite s := by
    by_contra hfin; exact hs_uncount (@Finite.to_countable s (not_infinite_iff_finite.mp hfin))
  obtain ⟨f, hf⟩ := exists_injective_nat (ι × Fin d)
  let g : ι × Fin d → s := fun x ↦ Infinite.natEmbedding s (f x)
  exact ⟨fun i ↦ WithLp.toLp 2 fun k ↦ (g (i, k) : ℝ),
    hs.1.comp g ((Infinite.natEmbedding s).injective.comp hf)⟩

/-- Every generic configuration $p \colon \iota \to \mathbb{R}^d$ is in affine general position. -/
theorem IsGenericConfig.inGeneralPosition {ι : Type*} {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericConfig p) : EuclideanSpace.InGeneralPosition p := by
  classical
  intro s hs; let k := s.card
  let e : s ≃ Fin k := (Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))
  let colFn : Fin k → Option (Fin d) :=
    fun a ↦ if h : a.val = 0 then none else some ⟨a.val - 1, by omega⟩
  have hcol_inj : Function.Injective colFn := fun a b hab ↦ by
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp [colFn, ha, hb] at hab <;>
      exact Fin.ext (by omega)
  let A : Matrix (Fin k) (Fin k) (MvPolynomial (ι × Fin d) ℚ) := Matrix.of fun a b ↦
    match colFn b with | none => 1 | some r => MvPolynomial.X ((e.symm a).val, r)
  let q₀ : ι × Fin d → ℚ := fun x ↦
    if ∃ a : Fin k, (e.symm a).val = x.1 ∧ colFn a = some x.2 then 1 else 0
  have hAq₀_tri : (A.map (MvPolynomial.eval q₀)).IsLowerTriangular := fun a b hab ↦ by
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    have hcb : colFn b = some ⟨b.val - 1, by omega⟩ := by simp [colFn, show b.val ≠ 0 by omega]
    simp only [Matrix.map_apply, Matrix.of_apply, A, hcb, MvPolynomial.eval_X, q₀,
      ite_eq_right_iff]
    rintro ⟨a', ha'1, ha'2⟩
    exact (hab'.ne ((e.symm.injective (Subtype.ext ha'1.symm)).trans
      (hcol_inj (ha'2.trans hcb.symm)))).elim
  have hAq₀_diag : ∀ a : Fin k, (A.map (MvPolynomial.eval q₀)) a a = 1 := fun a ↦ by
    by_cases ha0 : a.val = 0
    · simp [A, show colFn a = none by simp [colFn, ha0]]
    · have hca : colFn a = some ⟨a.val - 1, by omega⟩ := by simp [colFn, ha0]
      simp only [Matrix.map_apply, Matrix.of_apply, A, hca, MvPolynomial.eval_X, q₀,
        ite_eq_left_iff]; exact fun h ↦ (h ⟨a, rfl, hca⟩).elim
  have hdet_ne : A.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 : MvPolynomial.eval q₀ A.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.det_of_isLowerTriangular _ hAq₀_tri]
      exact Finset.prod_eq_one fun a _ ↦ hAq₀_diag a
    rwa [h0, map_zero] at h1
  let φ := (MvPolynomial.aeval (R := ℚ) (fun x : ι × Fin d ↦ p x.1 x.2)).toRingHom
  have hli_rows := Matrix.linearIndependent_rows_of_det_ne_zero (A := A.map φ) <| by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 ↦ hdet_ne (algebraicIndependent_iff.mp hp A.det h0)
  rw [affineIndependent_iff_of_fintype]; intro w hw hcomb
  have hsum : ∑ a : Fin k, w (e.symm a) • (A.map φ).row a = 0 := by
    ext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.row_apply, Matrix.map_apply, Matrix.of_apply, A]
    cases hb : colFn b with
    | none => simpa [φ] using (e.symm.sum_comp w).trans hw
    | some r =>
      have hr := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) hcomb
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw
        (0 : EuclideanSpace ℝ (Fin d)), Finset.weightedVSubOfPoint_apply] at hr
      simp only [vsub_eq_sub, sub_zero, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hr
      simpa [φ] using (e.symm.sum_comp fun i : s ↦ w i * p i.val r).trans hr
  exact fun i ↦ by
    simpa using Fintype.linearIndependent_iff.mp hli_rows (fun a ↦ w (e.symm a)) hsum (e i)

/-- Every generic configuration on at least $d + 1$ vertices affinely spans $\mathbb{R}^d$. -/
theorem IsGenericConfig.affineSpan_eq_top {ι : Type*} [Fintype ι] {d : ℕ}
    (hcard : d + 1 ≤ Fintype.card ι) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericConfig p) : affineSpan ℝ (Set.range p) = ⊤ :=
  hp.inGeneralPosition.affineSpan_eq_top hcard

/-- Every generic configuration in positive dimension $d > 0$ is injective. -/
theorem IsGenericConfig.injective {ι : Type*} {d : ℕ} (hd : 0 < d)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) : Function.Injective p :=
  hp.inGeneralPosition.injective hd

/-- No generic configuration can have a rational coordinate. -/
theorem not_isGenericConfig_of_apply_eq_ratCast {ι : Type*} {d : ℕ}
    {p : ι → EuclideanSpace ℝ (Fin d)} {i : ι} {k : Fin d} {q : ℚ}
    (h : p i k = (q : ℝ)) : ¬ IsGenericConfig p := fun hp ↦ by
  let P : MvPolynomial (ι × Fin d) ℚ := MvPolynomial.X (i, k) - MvPolynomial.C q
  have hPeq : P = 0 := algebraicIndependent_iff.mp hp P (by simp [P, h])
  simpa [P] using congrArg (MvPolynomial.eval (fun _ : ι × Fin d ↦ q + 1)) hPeq

/-- The planar unit-square configuration is not generic (its coordinates are rational). -/
theorem not_isGenericConfig_unitSquareConfig : ¬ IsGenericConfig unitSquareConfig :=
  not_isGenericConfig_of_apply_eq_ratCast (i := 0) (k := 0) (q := 0) (by simp)
end GenericConfig

section SymbolicRigidityRows

private noncomputable def symRigidityEntry {ι : Type*} [DecidableEq ι] (d : ℕ) (e : Sym2 ι)
    (x : ι × Fin d) : MvPolynomial (ι × Fin d) ℚ :=
  Sym2.lift ⟨fun i j ↦
      (if x.1 = i then MvPolynomial.X (i, x.2) - MvPolynomial.X (j, x.2) else 0) +
      (if x.1 = j then MvPolynomial.X (j, x.2) - MvPolynomial.X (i, x.2) else 0),
    fun _ _ ↦ add_comm _ _⟩ e

private lemma aeval_symRigidityEntry {ι : Type*} [DecidableEq ι] {d : ℕ}
    (r : ι → EuclideanSpace ℝ (Fin d)) (e : Sym2 ι) (x : ι × Fin d) :
    MvPolynomial.aeval (fun y : ι × Fin d ↦ r y.1 y.2) (symRigidityEntry d e x) =
      undirectedRigidityRow r e (Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ))) := by
  induction e using Sym2.inductionOn with | _ i j =>
  rw [symRigidityEntry, Sym2.lift_mk, undirectedRigidityRow_mk, PiLp.inner_apply,
    Finset.sum_eq_single x.2]
  · simp only [map_add, map_sub, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Pi.single_apply]
    by_cases hxi : i = x.1 <;> by_cases hxj : j = x.1 <;>
      simp [hxi, hxj, eq_comm, EuclideanSpace.single]
  · intro k _ hkx
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Pi.single_apply]
    by_cases hxi : i = x.1 <;> by_cases hxj : j = x.1 <;>
      simp [hxi, hxj, EuclideanSpace.single, hkx]
  · exact fun hx ↦ (hx (Finset.mem_univ x.2)).elim

private lemma evalCoord_injective {ι : Type*} [Finite ι] [DecidableEq ι] (d : ℕ) :
    Function.Injective (fun (φ : (ι → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ) (x : ι × Fin d) ↦
      φ (Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)))) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  intro φ₁ φ₂ h; refine LinearMap.ext fun u ↦ ?_
  have hu : u = ∑ x : ι × Fin d, u x.1 x.2 • Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)) := by
    ext i k
    simp [Fintype.sum_prod_type, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Pi.single_apply, EuclideanSpace.single]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg (u x.1 x.2 • ·) (congr_fun h x)

/-- Generic specialization maximality: any set of undirected rigidity rows linearly independent at
some configuration $q$ is linearly independent at every generic configuration $p$. -/
theorem linearIndepOn_undirectedRigidityRow_of_isGenericConfig {ι : Type*} [Finite ι] {d : ℕ}
    {p q : ι → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) {I : Set (Sym2 ι)}
    (hq : LinearIndepOn ℝ (undirectedRigidityRow q) I) :
    LinearIndepOn ℝ (undirectedRigidityRow p) I := by
  let _ : Fintype ι := Fintype.ofFinite ι; classical
  let evalCoord : ((ι → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ) →ₗ[ℝ] (ι × Fin d → ℝ) :=
    { toFun := fun φ x ↦ φ (Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have heval_ker : LinearMap.ker evalCoord = ⊥ := LinearMap.ker_eq_bot.mpr (evalCoord_injective d)
  let A : Matrix I (ι × Fin d) (MvPolynomial (ι × Fin d) ℚ) :=
    Matrix.of fun e x ↦ symRigidityEntry d e.val x
  let φ_q := (MvPolynomial.aeval (R := ℚ) (fun y : ι × Fin d ↦ q y.1 y.2)).toRingHom
  let φ_p := (MvPolynomial.aeval (R := ℚ) (fun y : ι × Fin d ↦ p y.1 y.2)).toRingHom
  have hrow_q : (A.map φ_q).row = evalCoord ∘ fun e : I ↦ undirectedRigidityRow q e.val :=
    funext₂ fun e x ↦ aeval_symRigidityEntry q e.val x
  have hrow_p : (A.map φ_p).row = evalCoord ∘ fun e : I ↦ undirectedRigidityRow p e.val :=
    funext₂ fun e x ↦ aeval_symRigidityEntry p e.val x
  obtain ⟨c, hc⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
    (hrow_q ▸ (LinearMap.linearIndependent_iff evalCoord heval_ker).mpr hq)
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hc
  have hdet_p : ((A.map φ_p).submatrix id c).det ≠ 0 := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 ↦ hc (by rw [algebraicIndependent_iff.mp hp _ h0, map_zero])
  exact (LinearMap.linearIndependent_iff evalCoord heval_ker).mp <|
    hrow_p ▸ Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr ⟨c, hdet_p⟩

/-- Generic invariance of linear independence of undirected rigidity rows on a finite vertex set. -/
theorem linearIndepOn_undirectedRigidityRow_iff_of_isGenericConfig {ι : Type*} [Finite ι] {d : ℕ}
    {p q : ι → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) (hq : IsGenericConfig q)
    {I : Set (Sym2 ι)} :
    LinearIndepOn ℝ (undirectedRigidityRow p) I ↔ LinearIndepOn ℝ (undirectedRigidityRow q) I :=
  ⟨linearIndepOn_undirectedRigidityRow_of_isGenericConfig hq,
   linearIndepOn_undirectedRigidityRow_of_isGenericConfig hp⟩

/-- All generic configurations in $\mathbb{R}^d$ on a finite vertex set induce the exact same
vector matroid on `E : Set (Sym2 ι)`. -/
theorem vectorMatroid_undirectedRigidityRow_eq_of_isGenericConfig {ι : Type*} [Finite ι] {d : ℕ}
    {p q : ι → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) (hq : IsGenericConfig q)
    (E : Set (Sym2 ι)) :
    Matroid.vectorMatroid ℝ (undirectedRigidityRow p) E =
      Matroid.vectorMatroid ℝ (undirectedRigidityRow q) E :=
  Matroid.ext_indep
    ((Matroid.vectorMatroid_ground ℝ _ E).trans (Matroid.vectorMatroid_ground ℝ _ E).symm)
    fun _ _ ↦ by
      rw [Matroid.vectorMatroid_indep_iff_linearIndepOn,
        Matroid.vectorMatroid_indep_iff_linearIndepOn]
      exact and_congr_right fun _ ↦ linearIndepOn_undirectedRigidityRow_iff_of_isGenericConfig hp hq
end SymbolicRigidityRows

end EuclideanGeometry

/-! ### Generic rigidity matroid, rank, independence, bridges, connectivity, and redundancy -/

namespace SimpleGraph

section RigidityMatroid
variable {ι : Type*}

/-- The generic $d$-dimensional rigidity matroid $\mathcal{R}_d(G)$ on $E_G$. -/
noncomputable def rigidityMatroid [Finite ι] (G : SimpleGraph ι) (d : ℕ) : Matroid (Sym2 ι) :=
  Matroid.vectorMatroid ℝ (EuclideanGeometry.undirectedRigidityRow
    (@EuclideanGeometry.exists_isGenericConfig ι Finite.to_countable d).choose) G.edgeSet

/-- At every generic configuration $p$, `G.rigidityMatroid d` is the vector matroid of its
undirected rigidity rows. -/
theorem rigidityMatroid_eq_vectorMatroid [Finite ι] (G : SimpleGraph ι) {d : ℕ}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : EuclideanGeometry.IsGenericConfig p) :
    G.rigidityMatroid d =
      Matroid.vectorMatroid ℝ (EuclideanGeometry.undirectedRigidityRow p) G.edgeSet :=
  EuclideanGeometry.vectorMatroid_undirectedRigidityRow_eq_of_isGenericConfig
    (@EuclideanGeometry.exists_isGenericConfig ι Finite.to_countable d).choose_spec hp G.edgeSet

/-- The ground set of `G.rigidityMatroid d` is `G.edgeSet`. -/
@[simp, grind =] theorem rigidityMatroid_ground [Finite ι] (G : SimpleGraph ι) (d : ℕ) :
    (G.rigidityMatroid d).E = G.edgeSet := rfl

/-- Every generic rigidity matroid is finitary. -/
instance instFinitaryRigidityMatroid [Finite ι] (G : SimpleGraph ι) (d : ℕ) :
    (G.rigidityMatroid d).Finitary := by dsimp [rigidityMatroid]; infer_instance

/-- Every generic rigidity matroid on a finite vertex set has finite rank. -/
instance instRankFiniteRigidityMatroid [Finite ι] (G : SimpleGraph ι) (d : ℕ) :
    (G.rigidityMatroid d).RankFinite :=
  have _ : (G.rigidityMatroid d).Finite := ⟨Set.toFinite G.edgeSet⟩; inferInstance

/-- Independence in $\mathcal{R}_d(G)$ is linear independence of generic rigidity rows. -/
theorem rigidityMatroid_indep_iff_of_isGenericConfig [Finite ι] (G : SimpleGraph ι) {d : ℕ}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : EuclideanGeometry.IsGenericConfig p)
    {I : Set (Sym2 ι)} : (G.rigidityMatroid d).Indep I ↔
      I ⊆ G.edgeSet ∧ LinearIndepOn ℝ (EuclideanGeometry.undirectedRigidityRow p) I := by
  rw [G.rigidityMatroid_eq_vectorMatroid hp, Matroid.vectorMatroid_indep_iff_linearIndepOn]

/-- Restricting $\mathcal{R}_d(H)$ to $E_G$ ($G \le H$) yields $\mathcal{R}_d(G)$. -/
theorem rigidityMatroid_restrict_of_le [Finite ι] {G H : SimpleGraph ι} (hle : G ≤ H) (d : ℕ) :
    (H.rigidityMatroid d).restrict G.edgeSet = G.rigidityMatroid d :=
  Matroid.vectorMatroid_restrict ℝ _ (edgeSet_mono hle)

/-- Deleting an edge $\{e\}$ from $G$ corresponds to matroid deletion in $\mathcal{R}_d(G)$. -/
theorem rigidityMatroid_deleteEdges_singleton [Finite ι] (G : SimpleGraph ι) (d : ℕ) (e : Sym2 ι) :
    (G.deleteEdges {e}).rigidityMatroid d = (G.rigidityMatroid d).delete {e} := by
  rw [rigidityMatroid, rigidityMatroid, Matroid.vectorMatroid_delete, edgeSet_deleteEdges]

/-- The generic $d$-dimensional rigidity rank $r_d(G) := \mathrm{rank}(\mathcal{R}_d(G))$. -/
noncomputable def rigidityRank [Finite ι] (G : SimpleGraph ι) (d : ℕ) : ℕ :=
  (G.rigidityMatroid d).rank

/-- Definitional unfolding of `SimpleGraph.rigidityRank`. -/
theorem rigidityRank_def [Finite ι] (G : SimpleGraph ι) (d : ℕ) :
    G.rigidityRank d = (G.rigidityMatroid d).rank := rfl
end RigidityMatroid

section StressRankDuality

private lemma sum_stress_edge_pair {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : SimpleGraph ι) [DecidableRel G.Adj] (p u : ι → V)
    (c : G.edgeSet → ℝ) :
    ∑ i : ι, ∑ j : ι,
        (if h : G.Adj i j then c ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) *
          ⟪p i - p j, u i - u j⟫_ℝ =
      2 * ∑ e : G.edgeSet, c e * EuclideanGeometry.undirectedRigidityRow p e.val u := by
  classical
  let f : G.edgeSet → ℝ := fun e ↦ c e * EuclideanGeometry.undirectedRigidityRow p e.val u
  have h1 : ∑ i : ι, ∑ j : ι,
        (if h : G.Adj i j then c ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) *
          ⟪p i - p j, u i - u j⟫_ℝ =
      ∑ e : G.edgeSet, ∑ ij : ι × ι,
        if G.Adj ij.1 ij.2 ∧ s(ij.1, ij.2) = e.val then f e else 0 := by
    rw [← Fintype.sum_prod_type', Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases h : G.Adj ij.1 ij.2
    · simp only [h, ↓reduceDIte, true_and]
      rw [Finset.sum_eq_single ⟨s(ij.1, ij.2), G.mem_edgeSet.mpr h⟩]
      · simp [f]
      · exact fun _ _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ (hne (Subtype.ext heq.symm)).elim
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    · simp [h]
  rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.inductionOn with | _ a b =>
  have hab : G.Adj a b := he
  have hset : (Finset.univ.filter fun ij : ι × ι ↦ G.Adj ij.1 ij.2 ∧ s(ij.1, ij.2) = s(a, b)) =
      {(a, b), (b, a)} := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
    exact ⟨And.right, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨hab, Or.inl ⟨rfl, rfl⟩⟩)
      fun ⟨rfl, rfl⟩ ↦ ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩⟩
  rw [← Finset.sum_filter, hset, Finset.sum_const,
    Finset.card_pair fun h ↦ hab.ne (Prod.mk.inj h).1, nsmul_eq_mul, Nat.cast_ofNat]

private lemma finrank_span_undirectedRigidityRow_and_stress {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (G : SimpleGraph ι) (p : ι → V) :
    Module.finrank ℝ (Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow p '' G.edgeSet)) =
      Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) ∧
    Module.finrank ℝ (EuclideanGeometry.equilibriumStressSubmodule G p) +
      Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) =
      Nat.card G.edgeSet := by
  classical
  let R₀ : (ι → V) →ₗ[ℝ] (G.edgeSet → ℝ) :=
    LinearMap.pi fun e : G.edgeSet ↦ EuclideanGeometry.undirectedRigidityRow p e.val
  have hker : LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) = LinearMap.ker R₀ := by
    ext u; simp only [LinearMap.mem_ker, funext_iff, EuclideanGeometry.asimowRothRigidityMap_apply,
      LinearMap.pi_apply, Pi.zero_apply, Subtype.forall, Prod.forall, Sym2.forall,
      SimpleGraph.mem_edgeSet, EuclideanGeometry.undirectedRigidityRow_mk, R₀]
  have hrange_eq :
      Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) =
        Module.finrank ℝ (LinearMap.range R₀) :=
    ((EuclideanGeometry.asimowRothRigidityMap G p).quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans R₀.quotKerEquivRange)).finrank_eq
  let eL2 := EuclideanSpace.equiv G.edgeSet ℝ
  let W : Submodule ℝ (EuclideanSpace ℝ G.edgeSet) :=
    Submodule.map eL2.symm.toLinearEquiv.toLinearMap (LinearMap.range R₀)
  have hmem_W_orth : ∀ x : EuclideanSpace ℝ G.edgeSet, x ∈ Wᗮ ↔
      ∀ u : ι → V, ∑ e : G.edgeSet, x e * EuclideanGeometry.undirectedRigidityRow p e.val u =
          0 := by
    intro x; rw [Submodule.mem_orthogonal]; refine ⟨fun hx u ↦ ?_, ?_⟩
    · simpa [eL2, R₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
        hx (eL2.symm (R₀ u)) (Submodule.mem_map_of_mem ⟨u, rfl⟩)
    · rintro hx _ ⟨_, ⟨u, rfl⟩, rfl⟩
      simpa [eL2, R₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hx u
  let toStress (x : EuclideanSpace ℝ G.edgeSet) (i j : ι) : ℝ :=
    if h : G.Adj i j then x ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0
  have htoStress_eq : ∀ x, EuclideanGeometry.IsEquilibriumStress G p (toStress x) ↔ x ∈ Wᗮ :=
    fun x ↦ by
    have hfs : EuclideanGeometry.IsFrameworkStress G (toStress x) :=
      ⟨fun i j ↦ by
        by_cases h : G.Adj i j
        · simpa [toStress, h, h.symm] using congrArg (fun e ↦ x e) (Subtype.ext Sym2.eq_swap)
        · simp [toStress, h, show ¬ G.Adj j i from fun hij ↦ h hij.symm],
       fun i j h ↦ by simp [toStress, h]⟩
    rw [hfs.isEquilibriumStress_iff_sum_inner_sub_eq_zero, hmem_W_orth]
    exact forall_congr' fun u ↦ by rw [sum_stress_edge_pair G p u (fun e ↦ x e)]; simp
  let fromStress (ω : EuclideanGeometry.equilibriumStressSubmodule G p) :
      EuclideanSpace ℝ G.edgeSet :=
    WithLp.toLp 2 fun e ↦ Sym2.lift ⟨fun i j ↦ ω.val i j, fun i j ↦ ω.property.1.symm i j⟩ e.val
  have hright : ∀ ω, toStress (fromStress ω) = ω.val := fun ω ↦ funext₂ fun i j ↦ by
    by_cases h : G.Adj i j <;> simp [toStress, fromStress, h, ω.property.1.eq_zero_of_not_adj]
  let stressEquiv : Wᗮ ≃ₗ[ℝ] EuclideanGeometry.equilibriumStressSubmodule G p :=
    { toFun := fun x ↦ ⟨toStress x.val, (htoStress_eq x.val).mpr x.property⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext₂ fun i j ↦ by
        by_cases h : G.Adj i j <;> simp [toStress, h]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext₂ fun i j ↦ by
        by_cases h : G.Adj i j <;> simp [toStress, h]
      invFun := fun ω ↦ ⟨fromStress ω, (htoStress_eq _).mp (hright ω ▸ ω.property)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        ext ⟨e, he⟩; induction e using Sym2.inductionOn with | _ i j =>
        simp [toStress, fromStress, G.mem_edgeSet.mp he]
      right_inv := fun ω ↦ Subtype.ext (hright ω) }
  let Ψ : (EuclideanSpace ℝ G.edgeSet) →ₗ[ℝ] ((ι → V) →ₗ[ℝ] ℝ) :=
    { toFun := fun x ↦ ∑ e : G.edgeSet, x e • EuclideanGeometry.undirectedRigidityRow p e.val
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hkerΨ : LinearMap.ker Ψ = Wᗮ := by
    ext x; rw [LinearMap.mem_ker, hmem_W_orth]
    exact ⟨fun hx u ↦ by
        simpa [Ψ, LinearMap.sum_apply, smul_eq_mul] using DFunLike.congr_fun hx u,
      fun hx ↦ LinearMap.ext fun u ↦ by simpa [Ψ, LinearMap.sum_apply, smul_eq_mul] using hx u⟩
  have hrangeΨ : LinearMap.range Ψ =
      Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow p '' G.edgeSet) :=
    le_antisymm (by rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun e _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.val, e.property, rfl⟩))
      (Submodule.span_le.mpr <| by rintro _ ⟨e, he, rfl⟩; exact ⟨EuclideanSpace.single ⟨e, he⟩ 1, by
        simp [Ψ, EuclideanSpace.single]⟩)
  have horth := W.finrank_add_finrank_orthogonal
  have hrnΨ := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [finrank_euclideanSpace, LinearEquiv.finrank_map_eq, ← hrange_eq, stressEquiv.finrank_eq,
    ← Nat.card_eq_fintype_card] at horth
  rw [hrangeΨ, hkerΨ, finrank_euclideanSpace, ← Nat.card_eq_fintype_card,
    stressEquiv.finrank_eq] at hrnΨ
  exact ⟨by omega, by omega⟩

/-- Stress--rigidity rank duality: $\dim \mathcal{S}(G, p) + \mathrm{rank}(R_{G, p}) = |E_G|$. -/
theorem finrank_equilibriumStressSubmodule_add_finrank_range_asimowRothRigidityMap
    {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : SimpleGraph ι) (p : ι → V) :
    Module.finrank ℝ (EuclideanGeometry.equilibriumStressSubmodule G p) +
        Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) =
      Nat.card G.edgeSet :=
  (finrank_span_undirectedRigidityRow_and_stress G p).2

/-- At any generic configuration $p$, $r_d(G) = \mathrm{rank}(R_{G, p})$. -/
theorem rigidityRank_eq_finrank_range_of_isGenericConfig {ι : Type*} [Finite ι]
    (G : SimpleGraph ι) {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanGeometry.IsGenericConfig p) :
    G.rigidityRank d =
      Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have _ : Module.Finite ℝ
      ↥(Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow p '' G.edgeSet)) :=
    FiniteDimensional.span_of_finite ℝ ((Set.toFinite G.edgeSet).image _)
  rw [rigidityRank_def, G.rigidityMatroid_eq_vectorMatroid hp,
    Matroid.vectorMatroid_rank_eq_finrank, (finrank_span_undirectedRigidityRow_and_stress G p).1]

/-- Generic stress--rigidity rank duality: $\dim \mathcal{S}(G, p) + r_d(G) = |E_G|$. -/
theorem finrank_equilibriumStressSubmodule_add_rigidityRank_of_isGenericConfig {ι : Type*}
    [Fintype ι] (G : SimpleGraph ι) {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanGeometry.IsGenericConfig p) :
    Module.finrank ℝ (EuclideanGeometry.equilibriumStressSubmodule G p) + G.rigidityRank d =
      Nat.card G.edgeSet := by
  rw [rigidityRank_eq_finrank_range_of_isGenericConfig G hp]
  exact finrank_equilibriumStressSubmodule_add_finrank_range_asimowRothRigidityMap G p

/-- Generic maximality of rigidity rank: $\mathrm{rank}(R_{G, p}) \le r_d(G)$ for all $p$. -/
theorem finrank_range_asimowRothRigidityMap_le_rigidityRank {ι : Type*} [Finite ι]
    (G : SimpleGraph ι) {d : ℕ} (p : ι → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) ≤
      G.rigidityRank d := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨p₀, hp₀⟩ := @EuclideanGeometry.exists_isGenericConfig ι Finite.to_countable d
  let M := Matroid.vectorMatroid ℝ (EuclideanGeometry.undirectedRigidityRow p) G.edgeSet
  have _ : Module.Finite ℝ
      ↥(Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow p '' G.edgeSet)) :=
    FiniteDimensional.span_of_finite ℝ ((Set.toFinite G.edgeSet).image _)
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hB_indep : (G.rigidityMatroid d).Indep B :=
    (G.rigidityMatroid_indep_iff_of_isGenericConfig hp₀).mpr ⟨hB.subset_ground,
      EuclideanGeometry.linearIndepOn_undirectedRigidityRow_of_isGenericConfig hp₀ hB.indep.2⟩
  calc Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p))
      = M.rank := by rw [Matroid.vectorMatroid_rank_eq_finrank,
          (finrank_span_undirectedRigidityRow_and_stress G p).1]
    _ = B.ncard := hB.ncard_eq_rank.symm
    _ = (G.rigidityMatroid d).rk B := hB_indep.rk_eq_ncard.symm
    _ ≤ G.rigidityRank d := (G.rigidityMatroid d).rk_le_rank B

/-- Monotonicity of generic rigidity rank along spanning subgraphs $G \le H$. -/
theorem rigidityRank_mono {ι : Type*} [Finite ι] {G H : SimpleGraph ι} (hle : G ≤ H) (d : ℕ) :
    G.rigidityRank d ≤ H.rigidityRank d := by
  rw [rigidityRank_def, rigidityRank_def, ← rigidityMatroid_restrict_of_le hle d,
    ← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Set.Subset.rfl]
  exact (H.rigidityMatroid d).rk_le_rank G.edgeSet

/-- The generic rigidity rank never exceeds the number of edges: $r_d(G) \le |E_G|$. -/
theorem rigidityRank_le_card_edgeSet {ι : Type*} [Finite ι] (G : SimpleGraph ι) (d : ℕ) :
    G.rigidityRank d ≤ Nat.card G.edgeSet := by
  obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig ι Finite.to_countable d
  rw [rigidityRank_eq_finrank_range_of_isGenericConfig G hp]
  exact EuclideanGeometry.finrank_range_asimowRothRigidityMap_le_card_edgeSet G p

/-- Maxwell's bound: $r_d(G) + \binom{d + 1}{2} \le d\,|\iota|$ for $|\iota| \ge d + 1$. -/
theorem rigidityRank_add_choose_le {ι : Type*} [Fintype ι] (G : SimpleGraph ι) {d : ℕ}
    (hcard : d + 1 ≤ Fintype.card ι) :
    G.rigidityRank d + (d + 1).choose 2 ≤ d * Fintype.card ι := by
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig ι d
  have htriv : d * (d + 1) / 2 ≤
      Module.finrank ℝ (LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p)) := by
    rw [← EuclideanGeometry.finrank_trivialFlexSubmodule_of_affineSpan_eq_top
      (hp.affineSpan_eq_top hcard)]
    exact Submodule.finrank_mono
      (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
  have hrn := LinearMap.finrank_range_add_finrank_ker (EuclideanGeometry.asimowRothRigidityMap G p)
  simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hrn
  have hch : (d + 1).choose 2 = d * (d + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  rw [rigidityRank_eq_finrank_range_of_isGenericConfig G hp, hch, mul_comm d (Fintype.card ι)]
  omega

/-- Any spanning supergraph $H \ge G$ of a generically $d$-rigid graph has the same rank. -/
theorem rigidityRank_eq_of_le_of_add_choose_eq {ι : Type*} [Fintype ι] {G H : SimpleGraph ι}
    (hle : G ≤ H) {d : ℕ} (hcard : d + 1 ≤ Fintype.card ι)
    (hrk : G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card ι) :
    H.rigidityRank d = G.rigidityRank d := by
  have := rigidityRank_mono hle d; have := rigidityRank_add_choose_le H hcard; omega

/-- Graph isomorphisms preserve generic rigidity rank. -/
theorem Iso.rigidityRank_eq {ι κ : Type*} [Finite ι] [Finite κ] {G : SimpleGraph ι}
    {H : SimpleGraph κ} (σ : G ≃g H) (d : ℕ) : G.rigidityRank d = H.rigidityRank d := by
  let _ : Fintype ι := Fintype.ofFinite ι; let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig κ d
  rw [rigidityRank_eq_finrank_range_of_isGenericConfig G
      ((EuclideanGeometry.isGenericConfig_comp_iso_iff σ p).mpr hp),
    rigidityRank_eq_finrank_range_of_isGenericConfig H hp]
  let R_G := EuclideanGeometry.asimowRothRigidityMap G (p ∘ σ)
  let R_H := EuclideanGeometry.asimowRothRigidityMap H p
  let kerEquiv : LinearMap.ker R_G ≃ₗ[ℝ] LinearMap.ker R_H :=
    { toFun := fun u ↦ ⟨u.val ∘ σ.symm,
        (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff (G := H) (p := p)).mpr
          fun a b hab ↦ by
            simpa [Function.comp_apply, σ.apply_symm_apply] using
              (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff (G := G) (p :=
                  p ∘ σ)).mp u.property
                (σ.symm a) (σ.symm b) (σ.map_rel_iff.mp (by simpa [σ.apply_symm_apply] using hab))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ ⟨v.val ∘ σ,
        (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff (G := G) (p := p ∘ σ)).mpr
          fun a b hab ↦
            (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff (G := H) (p := p)).mp v.property
              (σ a) (σ b) (σ.map_rel_iff.mpr hab)⟩
      left_inv := fun u ↦ Subtype.ext <| funext fun i ↦ congrArg u.val (σ.symm_apply_apply i)
      right_inv := fun v ↦ Subtype.ext <| funext fun j ↦ congrArg v.val (σ.apply_symm_apply j) }
  have hrnG := LinearMap.finrank_range_add_finrank_ker R_G
  have hrnH := LinearMap.finrank_range_add_finrank_ker R_H
  simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_congr σ.toEquiv] at hrnG hrnH
  have := kerEquiv.finrank_eq
  change Module.finrank ℝ (LinearMap.range R_G) = Module.finrank ℝ (LinearMap.range R_H); omega

/-- Generic infinitesimal rigidity criterion on $|\iota| \ge d + 1$ vertices. -/
theorem isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) {d : ℕ} (hcard : d + 1 ≤ Fintype.card ι)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : EuclideanGeometry.IsGenericConfig p) :
    EuclideanGeometry.IsInfinitesimallyRigid G p ↔
      G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card ι := by
  have htop := hp.affineSpan_eq_top hcard
  have hle := EuclideanGeometry.rigidMotionDim_le_configDim_of_affineSpan_eq_top htop
  have hch : (d + 1).choose 2 = d * (d + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  rw [EuclideanGeometry.isInfinitesimallyRigid_iff_finrank_range_eq G htop,
    rigidityRank_eq_finrank_range_of_isGenericConfig G hp, hch, mul_comm d (Fintype.card ι)]
  omega
end StressRankDuality

section RigidityIndepBridgeConn
variable {ι : Type*}

/-- A finite simple graph $G$ is $\mathcal{R}_d$-independent if $E_G$ is independent in
$\mathcal{R}_d(G)$. -/
def IsRigidityIndep [Finite ι] (G : SimpleGraph ι) (d : ℕ) : Prop :=
  (G.rigidityMatroid d).Indep G.edgeSet

/-- Unfolding equation for `SimpleGraph.IsRigidityIndep`. -/
theorem isRigidityIndep_def [Finite ι] (G : SimpleGraph ι) (d : ℕ) :
    G.IsRigidityIndep d = (G.rigidityMatroid d).Indep G.edgeSet := rfl

/-- A finite simple graph $G$ is $\mathcal{R}_d$-independent iff $r_d(G) = |E_G|$. -/
theorem isRigidityIndep_iff_rigidityRank_eq_card_edgeSet [Finite ι] (G : SimpleGraph ι) (d : ℕ) :
    G.IsRigidityIndep d ↔ G.rigidityRank d = Nat.card G.edgeSet := by
  obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig ι Finite.to_countable d
  rw [IsRigidityIndep, G.rigidityMatroid_indep_iff_of_isGenericConfig hp,
    and_iff_right Set.Subset.rfl, rigidityRank_eq_finrank_range_of_isGenericConfig G hp,
    EuclideanGeometry.finrank_range_asimowRothRigidityMap_eq_card_edgeSet_iff]
  rfl

/-- At any generic configuration, $G$ is $\mathcal{R}_d$-independent iff $(G, p)$ has no nonzero
equilibrium stress. -/
theorem isRigidityIndep_iff_forall_isEquilibriumStress_eq_zero [Fintype ι] (G : SimpleGraph ι)
    {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)} (hp : EuclideanGeometry.IsGenericConfig p) :
    G.IsRigidityIndep d ↔
      ∀ ω : ι → ι → ℝ, EuclideanGeometry.IsEquilibriumStress G p ω → ω = 0 := by
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet]
  have hsum := finrank_equilibriumStressSubmodule_add_rigidityRank_of_isGenericConfig G hp
  have hzero : G.rigidityRank d = Nat.card G.edgeSet ↔
      Module.finrank ℝ (EuclideanGeometry.equilibriumStressSubmodule G p) = 0 := by omega
  rw [hzero, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  exact ⟨fun h ω hω ↦ h ω hω, fun h ω hω ↦ h ω hω⟩

/-- Every simple graph on at most $d + 1$ vertices is $\mathcal{R}_d$-independent. -/
theorem isRigidityIndep_of_card_le [Fintype ι] (G : SimpleGraph ι) {d : ℕ}
    (hcard : Fintype.card ι ≤ d + 1) : G.IsRigidityIndep d := by
  classical
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig ι d
  rw [isRigidityIndep_iff_forall_isEquilibriumStress_eq_zero G hp]; intro ω hω; ext i j
  by_cases hij : j = i
  · subst hij; exact hω.1.diag_eq_zero j
  · have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p i).mp
      (hp.inGeneralPosition.affineIndependent_of_card_le hcard)
    have h0 : ∑ k : ι, ω i k • (p k - p i) = 0 := by
      rw [show (∑ k : ι, ω i k • (p k - p i)) = -(∑ k : ι, ω i k • (p i - p k)) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by module,
        hω.2 i, neg_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hω.1.diag_eq_zero i, zero_smul,
      zero_add] at h0
    have hsum : ∑ k : {x : ι // x ≠ i}, ω i k.val • (p k.val - p i) = 0 := by
      rw [← h0]; exact Finset.sum_bij (fun k _ ↦ k.val)
        (fun k _ ↦ Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
    exact Fintype.linearIndependent_iff.mp hli (fun k ↦ ω i k.val) hsum ⟨j, hij⟩

/-- Downward monotonicity of $\mathcal{R}_d$-independence along spanning subgraphs $G \le H$. -/
theorem IsRigidityIndep.mono [Finite ι] {G H : SimpleGraph ι} (hle : G ≤ H) {d : ℕ}
    (hH : H.IsRigidityIndep d) : G.IsRigidityIndep d := by
  rw [IsRigidityIndep, ← rigidityMatroid_restrict_of_le hle d, Matroid.restrict_indep_iff]
  exact ⟨hH.subset (edgeSet_mono hle), Set.Subset.rfl⟩

/-- Graph isomorphisms preserve $\mathcal{R}_d$-independence. -/
theorem Iso.isRigidityIndep_iff {κ : Type*} [Finite ι] [Finite κ] {G : SimpleGraph ι}
    {H : SimpleGraph κ} (σ : G ≃g H) (d : ℕ) : G.IsRigidityIndep d ↔ H.IsRigidityIndep d := by
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet,
    isRigidityIndep_iff_rigidityRank_eq_card_edgeSet, σ.rigidityRank_eq d,
    Nat.card_congr σ.mapEdgeSet]

/-- A graph isomorphism $\sigma : G \simeq_g H$ induces a matroid isomorphism
$\mathcal{R}_d(G) \simeq \mathcal{R}_d(H)$ via edge transport. -/
noncomputable def Iso.rigidityMatroidIso {κ : Type*} [Finite ι] [Finite κ] {G : SimpleGraph ι}
    {H : SimpleGraph κ} (σ : G ≃g H) (d : ℕ) :
    (G.rigidityMatroid d).Iso (H.rigidityMatroid d) :=
  let eEq : (G.rigidityMatroid d).E ≃ (H.rigidityMatroid d).E :=
    { toFun := fun x ↦ ⟨Sym2.map σ x.val, (H.rigidityMatroid_ground d).symm ▸
        (σ.mapEdgeSet ⟨x.val, (G.rigidityMatroid_ground d) ▸ x.property⟩).property⟩
      invFun := fun y ↦ ⟨Sym2.map σ.symm y.val, (G.rigidityMatroid_ground d).symm ▸
        (σ.symm.mapEdgeSet ⟨y.val, (H.rigidityMatroid_ground d) ▸ y.property⟩).property⟩
      left_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
        induction e using Sym2.inductionOn with | _ a b =>
        simp [σ.symm_apply_apply])
      right_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
        induction e using Sym2.inductionOn with | _ a b =>
        simp [σ.apply_symm_apply]) }
  { toEquiv := eEq
    mapEquiv_restrictSubtype' := by
      let _ : Fintype ι := Fintype.ofFinite ι; let _ : Fintype κ := Fintype.ofFinite κ
      obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig κ d
      have hpσ : EuclideanGeometry.IsGenericConfig (p ∘ σ) :=
        (EuclideanGeometry.isGenericConfig_comp_iso_iff σ p).mpr hp
      refine Matroid.ext_indep (by simp [-rigidityMatroid_ground]) fun I _ ↦ ?_
      rw [Matroid.mapEquiv_indep_iff, Matroid.restrictSubtype_indep_iff,
        Matroid.restrictSubtype_indep_iff,
        G.rigidityMatroid_indep_iff_of_isGenericConfig hpσ,
        H.rigidityMatroid_indep_iff_of_isGenericConfig hp]
      refine and_congr
        ⟨fun _ _ ⟨y, _, hy⟩ ↦ hy ▸ (H.rigidityMatroid_ground d) ▸ y.property,
          fun _ _ ⟨x, _, hx⟩ ↦ hx ▸ (G.rigidityMatroid_ground d) ▸ x.property⟩ ?_
      let Φ : (ι → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (κ → EuclideanSpace ℝ (Fin d)) :=
        { toFun := fun u j ↦ u (σ.symm j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun v i ↦ v (σ i)
          left_inv := fun u ↦ funext fun i ↦ congrArg u (σ.symm_apply_apply i)
          right_inv := fun v ↦ funext fun j ↦ congrArg v (σ.apply_symm_apply j) }
      let Ψ : ((κ → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
          ((ι → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ) :=
        { toFun := fun f ↦ f.comp Φ.toLinearMap
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun g ↦ g.comp Φ.symm.toLinearMap
          left_inv := fun f ↦ LinearMap.ext fun v ↦ congrArg f (Φ.apply_symm_apply v)
          right_inv := fun g ↦ LinearMap.ext fun u ↦ congrArg g (Φ.symm_apply_apply u) }
      have hrow : ∀ e : Sym2 ι,
          EuclideanGeometry.undirectedRigidityRow (p ∘ σ) e =
            Ψ (EuclideanGeometry.undirectedRigidityRow p (Sym2.map σ e)) := by
        intro e
        induction e using Sym2.inductionOn with | _ a b =>
        ext u
        simp [Ψ, Φ, σ.symm_apply_apply]
      have hcomp : EuclideanGeometry.undirectedRigidityRow (p ∘ σ) =
          Ψ.toLinearMap ∘ (EuclideanGeometry.undirectedRigidityRow p ∘ Sym2.map σ) :=
        funext hrow
      have himg : Sym2.map σ '' ((↑) '' (eEq.symm '' I) : Set (Sym2 ι)) =
          ((↑) '' I : Set (Sym2 κ)) := by
        ext e
        simp only [Set.mem_image, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨a, ha, ⟨b, hb, hI, hba⟩, rfl⟩, rfl⟩
          have hval : (eEq ⟨a, ha⟩).val = b := by
            have := congrArg (fun z ↦ (eEq z).val) hba
            simpa only [Equiv.apply_symm_apply] using this.symm
          exact ⟨b, hb, hI, hval.symm⟩
        · rintro ⟨b, hb, hI, rfl⟩
          refine ⟨(eEq.symm ⟨b, hb⟩).val,
            ⟨_, (eEq.symm ⟨b, hb⟩).property, ⟨b, hb, hI, rfl⟩, rfl⟩, ?_⟩
          exact congrArg Subtype.val (eEq.apply_symm_apply ⟨b, hb⟩)
      rw [hcomp, Ψ.toLinearMap.linearIndepOn_iff_of_injOn Ψ.injective.injOn, ← himg]
      exact ⟨fun h ↦ h.image_of_comp _ _,
        fun h ↦ h.comp_of_image (Sym2.map.injective σ.injective).injOn⟩ }

/-- An unordered pair $e \in \mathrm{Sym}^2(\iota)$ is an $\mathcal{R}_d$-bridge of $G$. -/
def IsRigidityBridge [Finite ι] (G : SimpleGraph ι) (d : ℕ) (e : Sym2 ι) : Prop :=
  (G.rigidityMatroid d).IsColoop e

/-- Unfolding equation for `SimpleGraph.IsRigidityBridge`. -/
theorem isRigidityBridge_def [Finite ι] (G : SimpleGraph ι) (d : ℕ) (e : Sym2 ι) :
    G.IsRigidityBridge d e = (G.rigidityMatroid d).IsColoop e := rfl

/-- Rank-drop characterization of $\mathcal{R}_d$-bridges. -/
theorem isRigidityBridge_iff [Finite ι] (G : SimpleGraph ι) (d : ℕ) (e : Sym2 ι) :
    G.IsRigidityBridge d e ↔
      e ∈ G.edgeSet ∧ (G.deleteEdges {e}).rigidityRank d + 1 = G.rigidityRank d := by
  refine ⟨fun h ↦ ⟨h.mem_ground, ?_⟩, fun ⟨_, hrk⟩ ↦ ?_⟩
  · rw [rigidityRank_def, rigidityRank_def, rigidityMatroid_deleteEdges_singleton]
    exact h.deleteElem_rank_add_one_eq
  · by_contra hnot
    have heq := Matroid.deleteElem_rank_eq_of_not_isColoop (M := G.rigidityMatroid d) hnot
    rw [← rigidityMatroid_deleteEdges_singleton, ← rigidityRank_def, ← rigidityRank_def] at heq
    omega

/-- Graph isomorphisms preserve $\mathcal{R}_d$-bridges. -/
theorem Iso.isRigidityBridge_iff {κ : Type*} [Finite ι] [Finite κ] {G : SimpleGraph ι}
    {H : SimpleGraph κ} (σ : G ≃g H) (d : ℕ) (e : Sym2 ι) :
    G.IsRigidityBridge d e ↔ H.IsRigidityBridge d (Sym2.map σ e) := by
  have hdelIso : G.deleteEdges {e} ≃g H.deleteEdges {Sym2.map σ e} :=
    { toEquiv := σ.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp only [deleteEdges_adj, Set.mem_singleton_iff]
        refine and_congr σ.map_rel_iff (not_congr ?_)
        constructor
        · intro h; exact Sym2.map.injective σ.injective h
        · rintro rfl; rfl }
  have hmem : e ∈ G.edgeSet ↔ Sym2.map σ e ∈ H.edgeSet := by
    induction e using Sym2.inductionOn with | _ a b =>
    simp [σ.map_rel_iff]
  rw [SimpleGraph.isRigidityBridge_iff, SimpleGraph.isRigidityBridge_iff, hmem,
    hdelIso.rigidityRank_eq d, σ.rigidityRank_eq d]

/-- Every edge of an $\mathcal{R}_d$-independent graph is an $\mathcal{R}_d$-bridge. -/
theorem IsRigidityIndep.isRigidityBridge [Finite ι] {G : SimpleGraph ι} {d : ℕ}
    (hG : G.IsRigidityIndep d) {e : Sym2 ι} (he : e ∈ G.edgeSet) : G.IsRigidityBridge d e := by
  let _ : Fintype ι := Fintype.ofFinite ι; classical
  rw [isRigidityBridge_iff]
  have hdel := hG.mono (G.deleteEdges_le {e})
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet] at hG hdel
  have heq : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext x; simp [edgeSet_deleteEdges, Finset.mem_erase, and_comm]
  have hcard : Nat.card (G.deleteEdges {e}).edgeSet + 1 = Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, card_edgeSet, heq,
      Finset.card_erase_add_one (G.mem_edgeFinset.mpr he), Nat.card_eq_fintype_card, card_edgeSet]
  exact ⟨he, by omega⟩

/-- A graph $G$ is $\mathcal{R}_d$-connected if $|E_G| \ge 2$ and $\mathcal{R}_d(G)$ is
$2$-connected. -/
def IsRigidityConnected [Finite ι] (G : SimpleGraph ι) (d : ℕ) : Prop :=
  2 ≤ Nat.card G.edgeSet ∧ (G.rigidityMatroid d).Connected

/-- Unfolding equation for `SimpleGraph.IsRigidityConnected`. -/
theorem isRigidityConnected_def [Finite ι] (G : SimpleGraph ι) (d : ℕ) :
    G.IsRigidityConnected d = (2 ≤ Nat.card G.edgeSet ∧ (G.rigidityMatroid d).Connected) := rfl

/-- Equivalence characterization of `SimpleGraph.IsRigidityConnected`. -/
@[grind =] theorem isRigidityConnected_iff [Finite ι] {G : SimpleGraph ι} {d : ℕ} :
    G.IsRigidityConnected d ↔ 2 ≤ Nat.card G.edgeSet ∧ (G.rigidityMatroid d).Connected :=
  Iff.rfl

/-- Graph isomorphisms preserve $\mathcal{R}_d$-connectedness. -/
theorem Iso.isRigidityConnected_iff {κ : Type*} [Finite ι] [Finite κ] {G : SimpleGraph ι}
    {H : SimpleGraph κ} (σ : G ≃g H) (d : ℕ) :
    G.IsRigidityConnected d ↔ H.IsRigidityConnected d := by
  rw [SimpleGraph.isRigidityConnected_iff, SimpleGraph.isRigidityConnected_iff,
    Nat.card_congr σ.mapEdgeSet, (σ.rigidityMatroidIso d).connected_iff]

/-- Every $\mathcal{R}_d$-connected graph has no $\mathcal{R}_d$-bridges. -/
theorem IsRigidityConnected.not_isRigidityBridge [Finite ι] {G : SimpleGraph ι} {d : ℕ}
    (hG : G.IsRigidityConnected d) (e : Sym2 ι) :
    ¬ G.IsRigidityBridge d e := fun hb ↦ by
  have _ : (G.rigidityMatroid d).Connected := hG.2
  have hsing : G.edgeSet = {e} := hb.eq_singleton_of_connected
  have hcard : 2 ≤ Nat.card G.edgeSet := hG.1
  rw [hsing, Nat.card_eq_fintype_card, Set.card_singleton] at hcard; omega
end RigidityIndepBridgeConn

section RedundantRigidityGraph
variable {ι : Type*} [Fintype ι]

/-- A graph $G$ on $\iota$ is redundantly $d$-rigid if $|\iota| \ge d + 1$,
$r_d(G) + \binom{d + 1}{2} = d\,|\iota|$, and every single-edge deletion preserves this rank. -/
def IsRedundantlyRigidGraph (G : SimpleGraph ι) (d : ℕ) : Prop :=
  d + 1 ≤ Fintype.card ι ∧ G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card ι ∧
    ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).rigidityRank d + (d + 1).choose 2 = d * Fintype.card ι

/-- Unfolding equation for `SimpleGraph.IsRedundantlyRigidGraph`. -/
theorem isRedundantlyRigidGraph_def (G : SimpleGraph ι) (d : ℕ) :
    G.IsRedundantlyRigidGraph d = (d + 1 ≤ Fintype.card ι ∧
      G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card ι ∧ ∀ e ∈ G.edgeSet,
        (G.deleteEdges {e}).rigidityRank d + (d + 1).choose 2 = d * Fintype.card ι) := rfl

/-- Equivalence characterization of `SimpleGraph.IsRedundantlyRigidGraph`. -/
@[simp, grind =] theorem isRedundantlyRigidGraph_iff {G : SimpleGraph ι} {d : ℕ} :
    G.IsRedundantlyRigidGraph d ↔ d + 1 ≤ Fintype.card ι ∧
      G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card ι ∧ ∀ e ∈ G.edgeSet,
        (G.deleteEdges {e}).rigidityRank d + (d + 1).choose 2 = d * Fintype.card ι := Iff.rfl

/-- Planar specialization ($d = 2$) of `SimpleGraph.IsRedundantlyRigidGraph`. -/
theorem isRedundantlyRigidGraph_two_iff {G : SimpleGraph ι} :
    G.IsRedundantlyRigidGraph 2 ↔ 3 ≤ Fintype.card ι ∧ G.rigidityRank 2 + 3 = 2 * Fintype.card ι ∧
      ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).rigidityRank 2 + 3 = 2 * Fintype.card ι := by
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [isRedundantlyRigidGraph_iff, hch]

/-- Characterization of `SimpleGraph.IsRedundantlyRigidGraph` via absence of bridges. -/
theorem isRedundantlyRigidGraph_iff_not_isRigidityBridge {G : SimpleGraph ι} {d : ℕ} :
    G.IsRedundantlyRigidGraph d ↔
      d + 1 ≤ Fintype.card ι ∧ G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card ι ∧
        ∀ e ∈ G.edgeSet, ¬ G.IsRigidityBridge d e := by
  rw [isRedundantlyRigidGraph_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hrk ↦ forall₂_congr fun e he ↦ ?_
  rw [isRigidityBridge_iff, and_iff_right he]
  have hle := rigidityRank_mono (G.deleteEdges_le {e}) d
  have hdel : (G.deleteEdges {e}).rigidityRank d =
      (G.rigidityMatroid d).rk (G.deleteEdges {e}).edgeSet := by
    rw [rigidityRank_def, ← rigidityMatroid_restrict_of_le (G.deleteEdges_le {e}) d,
      ← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Set.Subset.rfl]
  have h2 := (G.rigidityMatroid d).rk_mono (show G.edgeSet ⊆ insert e (G.deleteEdges {e}).edgeSet by
    rw [edgeSet_deleteEdges, Set.insert_sdiff_self_of_mem he])
  have h3 := (G.rigidityMatroid d).rk_insert_le
    ((G.rigidityMatroid d).isRkFinite_set (G.deleteEdges {e}).edgeSet) e
  rw [← G.rigidityMatroid_ground d, Matroid.rk_ground, ← rigidityRank_def] at h2; omega

/-- Generic equivalence between `IsRedundantlyRigidGraph` and `IsRedundantlyRigid`. -/
theorem isRedundantlyRigidGraph_iff_isRedundantlyRigid {G : SimpleGraph ι} {d : ℕ}
    (hcard : d + 1 ≤ Fintype.card ι) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanGeometry.IsGenericConfig p) :
    G.IsRedundantlyRigidGraph d ↔ EuclideanGeometry.IsRedundantlyRigid G p := by
  rw [isRedundantlyRigidGraph_iff, and_iff_right hcard, EuclideanGeometry.isRedundantlyRigid_iff,
    isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig G hcard hp]
  exact and_congr_right fun _ ↦ forall₂_congr fun e _ ↦
    (isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig
      (G.deleteEdges {e}) hcard hp).symm

/-- Every generically $d$-rigid, $\mathcal{R}_d$-connected graph is redundantly $d$-rigid. -/
theorem IsRedundantlyRigidGraph.of_isRigidityConnected {G : SimpleGraph ι} {d : ℕ}
    (hcard : d + 1 ≤ Fintype.card ι)
    (hrk : G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card ι)
    (hconn : G.IsRigidityConnected d) :
    G.IsRedundantlyRigidGraph d :=
  isRedundantlyRigidGraph_iff_not_isRigidityBridge.mpr
    ⟨hcard, hrk, fun e _ ↦ hconn.not_isRigidityBridge e⟩

/-- Spanning-subgraph monotonicity of redundant $d$-rigidity ($G \le H$). -/
theorem IsRedundantlyRigidGraph.mono {G H : SimpleGraph ι} (hle : G ≤ H) {d : ℕ}
    (hG : G.IsRedundantlyRigidGraph d) : H.IsRedundantlyRigidGraph d := by
  have hV := hG.1; obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig ι d
  rw [isRedundantlyRigidGraph_iff_isRedundantlyRigid hV hp] at hG ⊢; exact hG.mono hle

/-- Graph isomorphisms preserve redundant $d$-rigidity. -/
theorem Iso.isRedundantlyRigidGraph_iff {κ : Type*} [Fintype κ] {G : SimpleGraph ι}
    {H : SimpleGraph κ} (σ : G ≃g H) (d : ℕ) :
    G.IsRedundantlyRigidGraph d ↔ H.IsRedundantlyRigidGraph d := by
  have hcard : Fintype.card ι = Fintype.card κ := Fintype.card_congr σ.toEquiv
  by_cases hV : d + 1 ≤ Fintype.card κ
  · obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig κ d
    rw [isRedundantlyRigidGraph_iff_isRedundantlyRigid (hcard.symm ▸ hV)
        ((EuclideanGeometry.isGenericConfig_comp_iso_iff σ p).mpr hp),
      isRedundantlyRigidGraph_iff_isRedundantlyRigid hV hp,
      EuclideanGeometry.isRedundantlyRigid_comp_iso_iff σ p]
  · exact iff_of_false (fun h ↦ hV (hcard ▸ h.1)) (fun h ↦ hV h.1)
end RedundantRigidityGraph

section RigidityMatroidWitnesses

/-- Positive witness: the complete graph $K_3$ is $\mathcal{R}_2$-independent. -/
theorem isRigidityIndep_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).IsRigidityIndep 2 :=
  isRigidityIndep_of_card_le (⊤ : SimpleGraph (Fin 3)) (by decide)

/-- Negative witness: the complete graph $K_4$ is not $\mathcal{R}_2$-independent. -/
theorem not_isRigidityIndep_top_fin_four_two :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsRigidityIndep 2 := by
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet]
  have hle := rigidityRank_add_choose_le (⊤ : SimpleGraph (Fin 4)) (d := 2) (by decide)
  have hcardV : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [hcardV, hch] at hle
  have hcard : Nat.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
    classical
    rw [Nat.card_eq_fintype_card, card_edgeSet]
    decide
  omega

/-- Negative witness: the complete graph $K_3$ is not $\mathcal{R}_2$-connected (every edge is a
bridge). -/
theorem not_isRigidityConnected_top_fin_three_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsRigidityConnected 2 := fun hconn ↦
  hconn.not_isRigidityBridge s((0 : Fin 3), 1)
    (isRigidityIndep_top_fin_three_two.isRigidityBridge (by decide))

/-- Positive witness: the complete graph $K_4$ is $\mathcal{R}_2$-connected. -/
theorem isRigidityConnected_top_fin_four_two :
    (⊤ : SimpleGraph (Fin 4)).IsRigidityConnected 2 := by
  classical
  let G : SimpleGraph (Fin 4) := ⊤
  let M := G.rigidityMatroid 2
  change 2 ≤ Nat.card G.edgeSet ∧ M.Connected
  have hGfin : G.edgeFinset.card = 6 := by decide
  have hcardE : Nat.card G.edgeSet = 6 := by
    rw [Nat.card_eq_fintype_card, card_edgeSet, hGfin]
  have hncardE : M.E.ncard = 6 := by
    rw [G.rigidityMatroid_ground 2, ← coe_edgeFinset, Set.ncard_coe_finset, hGfin]
  have htop : affineSpan ℝ (Set.range EuclideanGeometry.unitSquareConfig) = ⊤ :=
    EuclideanGeometry.inGeneralPosition_unitSquareConfig.affineSpan_eq_top (by decide)
  have hcardV : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hrkG : G.rigidityRank 2 = 5 := by
    have hupper := rigidityRank_add_choose_le G (d := 2) (by decide)
    have hfin := (EuclideanGeometry.isInfinitesimallyRigid_iff_finrank_range_eq G htop).mp
      EuclideanGeometry.isRedundantlyRigid_top_unitSquareConfig.isInfinitesimallyRigid
    have hlower := finrank_range_asimowRothRigidityMap_le_rigidityRank G
      EuclideanGeometry.unitSquareConfig
    have hch : (2 + 1).choose 2 = 3 := by decide
    rw [hcardV] at hfin
    rw [hcardV, hch] at hupper
    omega
  have hindep_proper : ∀ {Y : Set (Sym2 (Fin 4))}, Y ⊆ M.E → (M.E \ Y).Nonempty → M.Indep Y := by
    intro Y hYE ⟨e, heE, heY⟩
    have he : e ∈ G.edgeSet := (G.rigidityMatroid_ground 2) ▸ heE
    have hsub : Y ⊆ (G.deleteEdges {e}).edgeSet := by
      intro x hx
      rw [edgeSet_deleteEdges]
      exact ⟨(G.rigidityMatroid_ground 2) ▸ hYE hx, fun hxe ↦ heY (hxe ▸ hx)⟩
    have hrkDel : (G.deleteEdges {e}).rigidityRank 2 = 5 := by
      have hle : (G.deleteEdges {e}).rigidityRank 2 ≤ 5 :=
        (rigidityRank_mono (G.deleteEdges_le {e}) 2).trans hrkG.le
      have hfin := (EuclideanGeometry.isInfinitesimallyRigid_iff_finrank_range_eq
        (G.deleteEdges {e}) htop).mp
        (EuclideanGeometry.isRedundantlyRigid_top_unitSquareConfig.deleteEdges_singleton he)
      have hlower := finrank_range_asimowRothRigidityMap_le_rigidityRank (G.deleteEdges {e})
        EuclideanGeometry.unitSquareConfig
      rw [hcardV] at hfin
      omega
    have hcardDel : Nat.card (G.deleteEdges {e}).edgeSet = 5 := by
      have heq : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
        ext x; simp [edgeSet_deleteEdges, Finset.mem_erase, and_comm]
      have hadd := Finset.card_erase_add_one (G.mem_edgeFinset.mpr he)
      rw [Nat.card_eq_fintype_card, card_edgeSet, heq]
      omega
    have hindDel : (G.deleteEdges {e}).IsRigidityIndep 2 :=
      (isRigidityIndep_iff_rigidityRank_eq_card_edgeSet (G.deleteEdges {e}) 2).mpr
        (hrkDel.trans hcardDel.symm)
    rw [IsRigidityIndep, ← rigidityMatroid_restrict_of_le (G.deleteEdges_le {e}) 2,
      Matroid.restrict_indep_iff] at hindDel
    exact hindDel.1.subset hsub
  refine ⟨by omega, Matroid.connected_iff_forall_tutteConn_pos.mpr fun X hXE hX hcompl ↦ ?_⟩
  have hXind : M.Indep X := hindep_proper hXE hcompl
  have hcompl_ne : (M.E \ (M.E \ X)).Nonempty := by
    rwa [Set.sdiff_sdiff_cancel_left hXE]
  have hCind : M.Indep (M.E \ X) := hindep_proper Set.sdiff_subset hcompl_ne
  have hsum := M.tutteConn_add_rank X
  have hrkX : M.rk X = X.ncard := hXind.rk_eq_ncard
  have hrkC : M.rk (M.E \ X) = (M.E \ X).ncard := hCind.rk_eq_ncard
  have hncard_sum : X.ncard + (M.E \ X).ncard = M.E.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite X) (Set.toFinite _),
      Set.union_sdiff_cancel hXE]
  have hMrank : M.rank = 5 := hrkG
  omega

end RigidityMatroidWitnesses

end SimpleGraph

/-! ### Stress transport, small-graph global rigidity, and complete-graph stress rank -/

namespace EuclideanGeometry

section StressTransport

/-- Equilibrium stresses are invariant under pulling back along a graph isomorphism. -/
@[simp] theorem isEquilibriumStress_comp_iso_iff {ι ι' V : Type*} [Fintype ι] [Fintype ι']
    [AddCommGroup V] [Module ℝ V] {G' : SimpleGraph ι'} {G : SimpleGraph ι} (σ : G' ≃g G)
    (p : ι → V) (ω : ι → ι → ℝ) :
    IsEquilibriumStress G' (p ∘ σ) (fun i j ↦ ω (σ i) (σ j)) ↔ IsEquilibriumStress G p ω :=
  ⟨fun ⟨⟨hsym, hsupp⟩, hbal⟩ ↦ ⟨⟨fun i j ↦ by
      simpa [σ.apply_symm_apply] using hsym (σ.symm i) (σ.symm j),
    fun i j hij ↦ by
      simpa [σ.apply_symm_apply] using hsupp (σ.symm i) (σ.symm j)
        fun h ↦ hij (by simpa [σ.apply_symm_apply] using σ.map_rel_iff.mpr h)⟩,
    fun i ↦ by rw [← σ.toEquiv.sum_comp fun j : ι ↦ ω i j • (p i - p j)]
               simpa [Function.comp_apply, σ.apply_symm_apply] using hbal (σ.symm i)⟩,
   fun ⟨⟨hsym, hsupp⟩, hbal⟩ ↦ ⟨⟨fun i j ↦ hsym (σ i) (σ j),
      fun i j hij ↦ hsupp (σ i) (σ j) (mt σ.map_rel_iff.mp hij)⟩, fun i ↦ by
      have h := hbal (σ i)
      rwa [← σ.toEquiv.sum_comp fun j : ι ↦ ω (σ i) j • (p (σ i) - p j)] at h⟩⟩

/-- Pulling back a stress kernel along a graph isomorphism reindexes its stress matrix. -/
theorem stressMatrix_comp_iso {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] {G' : SimpleGraph ι'} {G : SimpleGraph ι} (σ : G' ≃g G) (ω : ι → ι → ℝ) :
    stressMatrix (fun i j ↦ ω (σ i) (σ j)) =
      Matrix.reindex σ.toEquiv.symm σ.toEquiv.symm (stressMatrix ω) := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  change stressMatrix (fun i j ↦ ω (σ i) (σ j)) i j = stressMatrix ω (σ i) (σ j)
  by_cases hij : i = j
  · subst hij; rw [stressMatrix_apply_diag, stressMatrix_apply_diag]
    exact Finset.sum_bij (fun k _ ↦ σ k)
      (fun k hk ↦ Finset.mem_erase.mpr ⟨σ.injective.ne (Finset.ne_of_mem_erase hk),
        Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ σ.injective h)
      (fun k hk ↦ ⟨σ.symm k, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hk)
        (by rw [← σ.apply_symm_apply k, h]), Finset.mem_univ _⟩, σ.apply_symm_apply k⟩)
      fun _ _ ↦ rfl
  · rw [stressMatrix_apply_of_ne _ hij, stressMatrix_apply_of_ne _ (σ.injective.ne hij)]

/-- Pulling back a stress kernel along a graph isomorphism preserves its stress matrix rank. -/
@[simp] theorem rank_stressMatrix_comp_iso {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {G' : SimpleGraph ι'} {G : SimpleGraph ι} (σ : G' ≃g G)
    (ω : ι → ι → ℝ) :
    (stressMatrix (fun i j ↦ ω (σ i) (σ j))).rank = (stressMatrix ω).rank := by
  rw [stressMatrix_comp_iso σ ω, Matrix.rank_reindex]

/-- The zero stress matrix has rank $0$. -/
theorem rank_stressMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (stressMatrix (0 : ι → ι → ℝ)).rank = 0 := by rw [stressMatrix_zero, Matrix.rank_zero]
end StressTransport

section SmallGraphGlobalRigidity
variable {ι : Type*} [Fintype ι] {d : ℕ}

private lemma exists_unit_orthogonal_inner_ne_zero {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∉ U) (hy : y ∉ U) :
    ∃ ν ∈ Uᗮ, ‖ν‖ = 1 ∧ ⟪ν, x⟫_ℝ ≠ 0 ∧ ⟪ν, y⟫_ℝ ≠ 0 := by
  let x' := Uᗮ.starProjection x; let y' := Uᗮ.starProjection y
  have hne : ∀ {v : EuclideanSpace ℝ (Fin d)}, v ∉ U → Uᗮ.starProjection v ≠ 0 := fun {v} hv h0 ↦
    hv (by
      have hd : v = U.starProjection v + Uᗮ.starProjection v := by simp
      rw [hd, h0, add_zero]; exact Submodule.starProjection_apply_mem U v)
  have hx'_ne := hne hx; have hy'_ne := hne hy
  have hproj : ∀ {z v : EuclideanSpace ℝ (Fin d)}, z ∈ Uᗮ →
      ⟪z, v⟫_ℝ = ⟪z, Uᗮ.starProjection v⟫_ℝ := fun hz ↦ by
    rw [← Submodule.inner_starProjection_left_eq_right, Uᗮ.starProjection_eq_self_iff.mpr hz]
  obtain ⟨w, hw_mem, hw_ne, hwx, hwy⟩ :
      ∃ w ∈ Uᗮ, w ≠ 0 ∧ ⟪w, x'⟫_ℝ ≠ 0 ∧ ⟪w, y'⟫_ℝ ≠ 0 := by
    by_cases hxy : ⟪x', y'⟫_ℝ ≠ 0
    · exact ⟨x', Submodule.starProjection_apply_mem Uᗮ x, hx'_ne,
        inner_self_ne_zero.mpr hx'_ne, hxy⟩
    · push Not at hxy
      refine ⟨x' + y', Uᗮ.add_mem (Submodule.starProjection_apply_mem Uᗮ x)
        (Submodule.starProjection_apply_mem Uᗮ y), fun h0 ↦ ?_, ?_, ?_⟩
      · have hxx : ⟪x', x' + y'⟫_ℝ = 0 := by rw [h0, inner_zero_right]
        rw [inner_add_right, hxy, add_zero, inner_self_eq_zero] at hxx; exact hx'_ne hxx
      · rw [inner_add_left, real_inner_comm x' y', hxy, add_zero]
        exact inner_self_ne_zero.mpr hx'_ne
      · rw [inner_add_left, hxy, zero_add]; exact inner_self_ne_zero.mpr hy'_ne
  refine ⟨‖w‖⁻¹ • w, Uᗮ.smul_mem ‖w‖⁻¹ hw_mem, norm_smul_inv_norm hw_ne, ?_, ?_⟩ <;>
    rw [hproj (Uᗮ.smul_mem ‖w‖⁻¹ hw_mem), real_inner_smul_left] <;>
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne)) (by assumption)

private lemma sub_notMem_span_of_inGeneralPosition {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanSpace.InGeneralPosition p) (hcard : Fintype.card ι ≤ d + 1)
    {w₀ z : ι} {W' : Finset ι} (hzw₀ : z ≠ w₀) (hw₀W' : w₀ ∉ W') (hzW' : z ∉ W') :
    p z - p w₀ ∉ Submodule.span ℝ ((fun w ↦ p w - p w₀) '' (W' : Set ι)) := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p w₀).mp
    (hp.affineIndependent_of_card_le hcard)
  have himg : (fun w : ι ↦ p w - p w₀) '' (W' : Set ι) =
      (fun k : {x : ι // x ≠ w₀} ↦ p k.val -ᵥ p w₀) '' {k | k.val ∈ W'} :=
    Set.ext fun _ ↦ ⟨fun ⟨w, hw, h⟩ ↦ ⟨⟨w, fun heq ↦ hw₀W' (heq ▸ hw)⟩, hw, h⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨k.val, hk, h⟩⟩
  rw [himg]; exact hli.notMem_span_image (x := ⟨z, hzw₀⟩) hzW'

/-- Small-graph generic global rigidity: on at most $d + 1$ vertices, a generic framework $(G, p)$
in $\mathbb{R}^d$ is globally rigid if and only if $G$ is the complete graph $K_\iota$. -/
theorem isGloballyRigid_iff_eq_top_of_card_le {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p)
    (hcard : Fintype.card ι ≤ d + 1) : IsGloballyRigid G p ↔ G = ⊤ := by
  classical
  refine ⟨fun hglob ↦ ?_, fun htop ↦ htop ▸ isGloballyRigid_top p⟩
  by_contra hne_top
  obtain ⟨u₀, v₀, huv₀, hnadj⟩ : ∃ u₀ v₀ : ι, u₀ ≠ v₀ ∧ ¬ G.Adj u₀ v₀ := by
    by_contra! hall
    exact hne_top (SimpleGraph.ext <| funext₂ fun u v ↦ propext ⟨fun h ↦ G.ne_of_adj h, hall u v⟩)
  have hcard2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, huv₀⟩
  let S : Finset ι := (Finset.univ.erase u₀).erase v₀
  rcases S.eq_empty_or_nonempty with hS_empty | ⟨w₀, hw₀⟩
  · let q : ι → EuclideanSpace ℝ (Fin d) := fun x ↦ if x = u₀ then p v₀ else p x
    have hmem2 : ∀ x : ι, x = u₀ ∨ x = v₀ := fun x ↦ by
      by_contra! h; exact Finset.notMem_empty x (hS_empty ▸ by simp [S, h.1, h.2])
    have hq_eq : AreFrameworkEquivalent G p q := fun a b hab ↦ by
      rcases hmem2 a with rfl | rfl <;> rcases hmem2 b with rfl | rfl <;>
        first | exact (G.loopless.irrefl _ hab).elim | exact (hnadj hab).elim |
          exact (hnadj hab.symm).elim
    have hcong := hglob q hq_eq u₀ v₀
    simp only [q, ↓reduceIte, huv₀.symm, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at hcong
    exact huv₀ (hp.injective (by omega) hcong)
  · have hw₀_ne_u : w₀ ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw₀)).1
    have hw₀_ne_v : w₀ ≠ v₀ := (Finset.mem_erase.mp hw₀).1
    let W' : Finset ι := S.erase w₀
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ ((fun w ↦ p w - p w₀) '' (W' : Set ι))
    obtain ⟨ν, hνU, hν_norm, hνu, hνv⟩ := exists_unit_orthogonal_inner_ne_zero
      (sub_notMem_span_of_inGeneralPosition (W' := W') hp.inGeneralPosition hcard hw₀_ne_u.symm
        (by simp [W']) (by simp [W', S]))
      (sub_notMem_span_of_inGeneralPosition (W' := W') hp.inGeneralPosition hcard hw₀_ne_v.symm
        (by simp [W']) (by simp [W', S]))
    have hcut : ∀ ⦃a b : ι⦄, a ∉ (S : Set ι) ∪ ({u₀} : Set ι) → b ∈ ({u₀} : Set ι) →
        ¬ G.Adj a b := fun a b ha hb ↦ by
      rw [Set.mem_singleton_iff] at hb; subst hb
      have hav : a = v₀ := by
        by_contra h; exact ha (Or.inl (Finset.mem_erase.mpr
          ⟨h, Finset.mem_erase.mpr ⟨fun h' ↦ ha (Or.inr h'), Finset.mem_univ a⟩⟩))
      subst hav; exact fun h ↦ hnadj h.symm
    have hS_orth : ∀ s ∈ (S : Set ι), ⟪ν, p s - p w₀⟫_ℝ = 0 := fun s hs ↦ by
      by_cases hsw : s = w₀
      · subst hsw; simp
      · exact (U.mem_orthogonal' ν).mp hνU _
          (Submodule.subset_span ⟨s, Finset.mem_erase.mpr ⟨hsw, hs⟩, rfl⟩)
    exact not_isGloballyRigid_of_hyperplane_cut hcut hν_norm hS_orth
      ⟨v₀, by simp [S, huv₀.symm], hνv⟩ ⟨u₀, Set.mem_singleton u₀, hνu⟩ hglob

/-- On at most $d + 1$ vertices, a generic framework $(G, p)$ admits only the zero stress. -/
theorem isEquilibriumStress_iff_eq_zero_of_card_le {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) (hcard : Fintype.card ι ≤ d + 1)
    {ω : ι → ι → ℝ} : IsEquilibriumStress G p ω ↔ ω = 0 :=
  ⟨fun hω ↦ (G.isRigidityIndep_iff_forall_isEquilibriumStress_eq_zero hp).mp
    (G.isRigidityIndep_of_card_le hcard) ω hω, fun h0 ↦ h0 ▸ isEquilibriumStress_zero G p⟩

/-- On at most $d + 1$ vertices, every generic framework has a unique equilibrium stress ($0$). -/
theorem existsUnique_isEquilibriumStress_of_card_le (G : SimpleGraph ι)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p)
    (hcard : Fintype.card ι ≤ d + 1) : ∃! ω : ι → ι → ℝ, IsEquilibriumStress G p ω := by
  simp only [isEquilibriumStress_iff_eq_zero_of_card_le hp hcard, existsUnique_eq]
end SmallGraphGlobalRigidity

section CompleteGraphMaxRankStress
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Maximal-rank PSD equilibrium stress on $K_\iota$ for any affinely spanning configuration. -/
theorem exists_isEquilibriumStress_top_posSemidef_rank_stressMatrix
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : affineSpan ℝ (Set.range p) = ⊤) :
    ∃ ω : ι → ι → ℝ, IsEquilibriumStress (⊤ : SimpleGraph ι) p ω ∧
      (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank + d + 1 = Fintype.card ι := by
  let eL2 := EuclideanSpace.equiv ι ℝ
  let C : Submodule ℝ (EuclideanSpace ℝ ι) :=
    Submodule.map eL2.symm.toLinearEquiv.toLinearMap (LinearMap.range (stressAffineEvalMap p))
  have hC_dim : Module.finrank ℝ C = d + 1 := by
    rw [LinearEquiv.finrank_map_eq, finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hp]
  let π : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Cᗮ.starProjection
  let M : Matrix ι ι ℝ := Matrix.of fun i j ↦ π (EuclideanSpace.single j 1) i
  have hM_symm : ∀ i j : ι, M i j = M j i := fun i j ↦ by
    have h : ∀ a b, M a b = ⟪EuclideanSpace.single a (1 : ℝ), Cᗮ.starProjection
        (EuclideanSpace.single b 1)⟫_ℝ := fun a b ↦ by simp [M, π, EuclideanSpace.inner_single_left]
    rw [h i j, h j i, ← Submodule.inner_starProjection_left_eq_right, real_inner_comm]
  have hM_mulVec : ∀ x : ι → ℝ, M *ᵥ x = eL2 (π (eL2.symm x)) := fun x ↦ by
    ext i
    have hlin : π (eL2.symm x) = ∑ j : ι, x j • π (EuclideanSpace.single j 1) := by
      rw [show eL2.symm x = ∑ j : ι, x j • EuclideanSpace.single j (1 : ℝ) by
        ext j; simp [eL2, EuclideanSpace.single, Pi.single_apply], map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul π (x j) _
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, eL2, EuclideanSpace.equiv,
      PiLp.continuousLinearEquiv_apply, hlin, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ hM_symm j i), fun x ↦ ?_⟩
    have hdot : star x ⬝ᵥ (M *ᵥ x) = ⟪eL2.symm x, Cᗮ.starProjection (eL2.symm x)⟫_ℝ := by
      rw [hM_mulVec, PiLp.inner_apply]
      simp [dotProduct, eL2, π, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hdot, ← Cᗮ.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Cᗮ _),
      ← Submodule.inner_starProjection_left_eq_right]; exact real_inner_self_nonneg
  have hM_aff : ∀ φ, M *ᵥ stressAffineEvalMap p φ = 0 := fun φ ↦ by
    have hmem : eL2.symm (stressAffineEvalMap p φ) ∈ C := ⟨stressAffineEvalMap p φ, ⟨φ, rfl⟩, rfl⟩
    have hd : eL2.symm (stressAffineEvalMap p φ) =
        C.starProjection (eL2.symm (stressAffineEvalMap p φ)) +
          π (eL2.symm (stressAffineEvalMap p φ)) := by simp [π]
    rw [C.starProjection_eq_self_iff.mpr hmem] at hd
    rw [hM_mulVec, show π (eL2.symm (stressAffineEvalMap p φ)) = 0 by simpa using hd.symm, map_zero]
  let ω : ι → ι → ℝ := fun i j ↦ if i = j then 0 else -M i j
  have hω_fs : IsFrameworkStress (⊤ : SimpleGraph ι) ω :=
    ⟨fun i j ↦ by by_cases h : i = j <;> simp [ω, h, eq_comm, hM_symm i j],
     fun i j hij ↦ by simp [ω, by_contra fun hne ↦ hij hne]⟩
  have hmat_eq : stressMatrix ω = M := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [stressMatrix_apply_diag]
      have hrow0 : ∑ k : ι, M i k = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congr_fun (hM_aff (0, 1)) i
      have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ M i k) (Finset.mem_univ i)
      have hoff : ∑ k ∈ Finset.univ.erase i, ω i k = -∑ k ∈ Finset.univ.erase i, M i k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [ω, (Finset.ne_of_mem_erase hk).symm]
      rw [hoff]; linarith
    · rw [stressMatrix_apply_of_ne ω hij]; simp [ω, hij]
  have hω_eq : IsEquilibriumStress (⊤ : SimpleGraph ι) p ω := by
    rw [hω_fs.isEquilibriumStress_iff_dual_mulVec_eq_zero, hmat_eq]
    intro ℓ; rw [show ℓ ∘ p = stressAffineEvalMap p (ℓ, 0) from funext fun _ ↦ by simp]
    exact hM_aff (ℓ, 0)
  have hrank : M.rank + d + 1 = Fintype.card ι := by
    have hr1 : LinearMap.range M.mulVecLin =
        Submodule.map eL2.toLinearEquiv.toLinearMap (LinearMap.range π.toLinearMap) := by
      rw [show M.mulVecLin = eL2.toLinearEquiv.toLinearMap.comp
          (π.toLinearMap.comp eL2.symm.toLinearEquiv.toLinearMap) from LinearMap.ext hM_mulVec,
        LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    have hrange_π : LinearMap.range π.toLinearMap = Cᗮ :=
      le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ Submodule.starProjection_apply_mem Cᗮ x)
        fun y hy ↦ ⟨y, Cᗮ.starProjection_eq_self_iff.mpr hy⟩
    have horth := Submodule.finrank_add_finrank_orthogonal C
    rw [finrank_euclideanSpace, hC_dim] at horth
    rw [← Matrix.finrank_range_mulVecLin, hr1, LinearEquiv.finrank_map_eq, hrange_π]; omega
  exact ⟨ω, hω_eq, hmat_eq ▸ hM_psd, hmat_eq ▸ hrank⟩

/-- Generic complete-graph maximal-rank equilibrium stress on $|\iota| \ge d + 1$ vertices. -/
theorem exists_isEquilibriumStress_top_rank_stressMatrix {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericConfig p) (hcard : d + 1 ≤ Fintype.card ι) :
    ∃ ω : ι → ι → ℝ, IsEquilibriumStress (⊤ : SimpleGraph ι) p ω ∧
      (stressMatrix ω).rank + d + 1 = Fintype.card ι :=
  let ⟨ω, hω, _, hrk⟩ := exists_isEquilibriumStress_top_posSemidef_rank_stressMatrix
    (hp.affineSpan_eq_top hcard)
  ⟨ω, hω, hrk⟩
end CompleteGraphMaxRankStress

end EuclideanGeometry
