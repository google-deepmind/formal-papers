module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffCorona
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Banach Algebra $H^\infty_b$, Gelfand Corona Duality, and Carleson's Corona Theorem

Building on the bounded holomorphic algebra $H^\infty(\Omega)$, corona tuples, and isometric
Cayley transport in `PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic`, this module
develops the commutative Banach algebra $H^\infty_b(\Omega) \subseteq C_b(\Omega, \mathbb{C})$
with its point-evaluation Gelfand characters, Gelfand's equivalence between weak-$*$ density in the
character space $\mathfrak{M}(A)$ and corona Bézout solvability, base cases in Lean with standard
axioms and
hypothesis-sharpness counterexamples, and Carleson's corona theorem on $B(0, 1)$
together with its upper-half-plane, rescaled, maximal-ideal, and Gelfand character-space density
consequences.

Architectural note: Carleson's 1962 proof (and
Wolff's $\bar{\partial}$ proof) of `carleson_corona_ball` combines Blaschke-outer factorizations,
Koszul anti-symmetric corrections $g_j = \varphi_j + \sum_k (a_{j,k} - a_{k,j}) f_k$ of smooth
partitions of unity $\varphi_j = \overline{f_j} / \sum_k |f_k|^2$, Carleson measure estimates along
stopping-time corona trees on $B(0, 1)$, and $H^1$-$\mathrm{BMO}$ duality for
$\partial_{\bar{z}} a_{j,k} = \varphi_j \partial_{\bar{z}} \varphi_k$.

## Main declarations

- `Complex.bcfZeroExtend`, `Complex.HInftyBanachAlg`, `Complex.isClosed_HInftyBanachAlg`,
  `Complex.hInftyCoord`, `Complex.evalCharacter`, `Complex.norm_character_apply_le`: the closed
  Banach subalgebra $H^\infty_b(\Omega) \subseteq C_b(\Omega, \mathbb{C})$, the coordinate element
  on $B(0, 1)$, and contractive point-evaluation Gelfand characters.
- `Complex.nhds_characterSpace_basis`, `Complex.denseRange_eval_iff_corona_bezout`: weak-$*$
  neighborhood basis and Gelfand's corona density equivalence on $\mathfrak{M}(A)$.
- `Complex.hasCoronaBezoutSolutionOn_of_exists_uniform_lower_bound`,
  `Complex.hasCoronaBezoutSolutionOn_fin_one_inv`,
  `Complex.isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound`,
  `Complex.hasCoronaBezoutSolutionOn_nontrivial_pair_ball`,
  `Complex.not_hasCoronaBezoutSolutionOn_one_sub_div_two_ball`,
  `Complex.not_hasCoronaBezoutSolutionOn_id_sq_ball`,
  `Complex.not_hasCoronaBezoutSolutionOn_fin_zero_ball`: base cases under standard Lean axioms
  (sharp $n = 1$
  inversion, $H^\infty_b(\Omega)$ unit characterization, concrete non-constant $n = 2$ disc pair)
  and hypothesis-sharpness counterexamples.
- `Complex.carleson_corona_ball`, `Complex.carleson_corona_upperHalfPlaneSet`,
  `Complex.carleson_corona_ball_rescaled`,
  `Complex.carleson_corona_upperHalfPlaneSet_rescaled`,
  `Complex.carleson_corona_HInftyBanachAlg_ball`,
  `Complex.ideal_span_eq_top_iff_exists_pos_lower_bound_ball`,
  `Complex.denseRange_evalCharacter_ball`: Carleson's corona theorem on $B(0, 1)$
  and its consequences on $\mathbb{H}$, rescaled $H^\infty$ tuples,
  unit-ideal generation in $H^\infty_b(B(0, 1))$, and Gelfand spectrum density.

## References

* Y. Estaremi, A. Ebadian, S. Esmaeili, *Composition operators on Harmonic Bloch-type spaces*,
  arXiv:2202.06553 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Metric Filter BoundedContinuousFunction WeakDual Ideal
open scoped Topology

namespace Complex

section HInftyBanachAlgebraAndGelfandEquivalence

/-- Extension by zero to $\mathbb{C}$ of a bounded continuous function $f \in C_b(\Omega,
\mathbb{C})$ on $\Omega \subseteq \mathbb{C}$. -/
noncomputable def bcfZeroExtend {Ω : Set ℂ} (f : Ω →ᵇ ℂ) (z : ℂ) : ℂ :=
  by classical exact if hz : z ∈ Ω then f ⟨z, hz⟩ else 0

/-- On $\Omega$, `bcfZeroExtend` agrees with evaluation of $f \in C_b(\Omega, \mathbb{C})$. -/
@[simp, grind =]
lemma bcfZeroExtend_of_mem {Ω : Set ℂ} (f : Ω →ᵇ ℂ) {z : ℂ} (hz : z ∈ Ω) :
    bcfZeroExtend f z = f ⟨z, hz⟩ := by
  classical simp [bcfZeroExtend, hz]

/-- Outside $\Omega$, `bcfZeroExtend` vanishes. -/
@[simp, grind =]
lemma bcfZeroExtend_of_notMem {Ω : Set ℂ} (f : Ω →ᵇ ℂ) {z : ℂ} (hz : z ∉ Ω) :
    bcfZeroExtend f z = 0 := by
  classical simp [bcfZeroExtend, hz]

/-- Explicit formula for `bcfZeroExtend`. -/
lemma bcfZeroExtend_def {Ω : Set ℂ} (f : Ω →ᵇ ℂ) (z : ℂ) :
    bcfZeroExtend f z = by classical exact if hz : z ∈ Ω then f ⟨z, hz⟩ else 0 := rfl

/-- The commutative $\mathbb{C}$-subalgebra $H^\infty_b(\Omega) \subseteq C_b(\Omega, \mathbb{C})$
of bounded continuous functions whose zero-extension is holomorphic on $\Omega$. -/
noncomputable def HInftyBanachAlg (Ω : Set ℂ) : Subalgebra ℂ (Ω →ᵇ ℂ) where
  carrier := {f : Ω →ᵇ ℂ | DifferentiableOn ℂ (bcfZeroExtend f) Ω}
  mul_mem' {f g} hf hg := by
    exact (hf.mul hg).congr fun _ hz ↦ by simp [hz]
  one_mem' := by
    exact (differentiableOn_const 1).congr fun _ hz ↦ by simp [hz]
  add_mem' {f g} hf hg := by
    exact (hf.add hg).congr fun _ hz ↦ by simp [hz]
  zero_mem' := by
    exact (differentiableOn_const 0).congr fun _ hz ↦ by simp [hz]
  algebraMap_mem' c := by
    exact (differentiableOn_const c).congr fun _ hz ↦ by
      simp [hz, Algebra.algebraMap_eq_smul_one]

/-- Membership characterization for `HInftyBanachAlg`. -/
@[simp, grind =]
lemma mem_HInftyBanachAlg_iff {Ω : Set ℂ} {f : Ω →ᵇ ℂ} :
    f ∈ HInftyBanachAlg Ω ↔ DifferentiableOn ℂ (bcfZeroExtend f) Ω := Iff.rfl

/-- Explicit carrier formula for `HInftyBanachAlg`. -/
lemma hInftyBanachAlg_def (Ω : Set ℂ) :
    (HInftyBanachAlg Ω : Set (Ω →ᵇ ℂ)) =
      {f : Ω →ᵇ ℂ | DifferentiableOn ℂ (bcfZeroExtend f) Ω} := rfl

/-- Weierstrass uniform-limit theorem in $C_b(\Omega, \mathbb{C})$: for any open domain $\Omega
\subseteq \mathbb{C}$, $H^\infty_b(\Omega)$ is a norm-closed subalgebra of $C_b(\Omega, \mathbb{C})$
(hence a commutative complex Banach algebra). -/
theorem isClosed_HInftyBanachAlg {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsClosed (HInftyBanachAlg Ω : Set (Ω →ᵇ ℂ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hlim
  have hunif : TendstoUniformlyOn (fun n ↦ bcfZeroExtend (F n)) (bcfZeroExtend f) atTop Ω := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn z hz
    rw [bcfZeroExtend_of_mem f hz, bcfZeroExtend_of_mem (F n) hz, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨z, hz⟩).trans_lt hn
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall hF) hΩ

/-- Complete Banach-algebra instance on $H^\infty_b(B(0, 1))$. -/
instance instCompleteSpaceHInftyBanachAlgBall :
    CompleteSpace (HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :=
  (isClosed_HInftyBanachAlg Metric.isOpen_ball).completeSpace_coe

/-- Bundling a planar function $f : \mathbb{C} \to \mathbb{C}$ satisfying `IsBoundedHolomorphicOn`
on $\Omega \subseteq \mathbb{C}$ into an element of `HInftyBanachAlg`. -/
noncomputable def toHInftyBanachAlg {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) : HInftyBanachAlg Ω := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : Ω ↦ f z.val)
    (hf.differentiableOn.continuousOn.comp_continuous continuous_subtypeVal fun z ↦ z.property)
    hf.exists_norm_le.choose (fun z ↦ hf.exists_norm_le.choose_spec.2 z.val z.property), ?_⟩
  refine hf.differentiableOn.congr fun z hz ↦ ?_
  rw [bcfZeroExtend_of_mem _ hz]
  rfl

/-- Pointwise evaluation of `toHInftyBanachAlg` on $z \in \Omega$. -/
@[simp, grind =]
lemma coe_toHInftyBanachAlg_apply {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) (z : Ω) :
    (toHInftyBanachAlg hf).val z = f z.val := rfl

/-- Explicit underlying function formula for `toHInftyBanachAlg`. -/
lemma coe_toHInftyBanachAlg_def {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn Ω f) :
    ((toHInftyBanachAlg hf).val : Ω → ℂ) = fun z : Ω ↦ f z.val := rfl

/-- Zero-extension of any element $F \in H^\infty_b(\Omega)$ satisfies `IsBoundedHolomorphicOn` on
$\Omega$ with modulus bound $\|F\|$. -/
theorem isBoundedHolomorphicOn_bcfZeroExtend {Ω : Set ℂ} (F : HInftyBanachAlg Ω) :
    IsBoundedHolomorphicOn Ω (bcfZeroExtend F.val) := by
  refine isBoundedHolomorphicOn_iff.mpr ⟨F.property, ‖F.val‖, norm_nonneg F.val, fun z hz ↦ ?_⟩
  rw [bcfZeroExtend_of_mem F.val hz]
  exact BoundedContinuousFunction.norm_coe_le_norm F.val ⟨z, hz⟩

/-- Pointwise norm bound $\|\mathrm{bcfZeroExtend}\, f.1\, z\| \le \|f\|$ for
$f \in H^\infty_b(\Omega)$. -/
lemma norm_bcfZeroExtend_le_norm {Ω : Set ℂ} (f : HInftyBanachAlg Ω) (z : ℂ) :
    ‖bcfZeroExtend f.val z‖ ≤ ‖f‖ := by
  by_cases hz : z ∈ Ω
  · rw [bcfZeroExtend_of_mem f.val hz]; exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨z,
      hz⟩
  · rw [bcfZeroExtend_of_notMem f.val hz, norm_zero]; exact norm_nonneg f

/-- Scalar multiplication rule for `bcfZeroExtend` at interior points of $\Omega$. -/
lemma bcfZeroExtend_smul_of_mem {Ω : Set ℂ} (c : ℂ) (f : HInftyBanachAlg Ω) {z : ℂ} (hz : z ∈ Ω) :
    bcfZeroExtend (c • f).val z = c * bcfZeroExtend f.val z := by
  rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]; rfl

/-- Multiplicativity of `bcfZeroExtend` on `HInftyBanachAlg Ω` at points of $\Omega$. -/
lemma bcfZeroExtend_mul_of_mem {Ω : Set ℂ} (f g : HInftyBanachAlg Ω) {z : ℂ} (hz : z ∈ Ω) :
    bcfZeroExtend (f * g).val z = bcfZeroExtend f.val z * bcfZeroExtend g.val z := by
  rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]; rfl

/-- Additivity of `bcfZeroExtend` on `HInftyBanachAlg Ω` at points of $\Omega$. -/
lemma bcfZeroExtend_add_of_mem {Ω : Set ℂ} (f g : HInftyBanachAlg Ω) {z : ℂ} (hz : z ∈ Ω) :
    bcfZeroExtend (f + g).val z = bcfZeroExtend f.val z + bcfZeroExtend g.val z := by
  rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]; rfl

/-- Evaluation of `bcfZeroExtend` on `1 : HInftyBanachAlg Ω` at points of $\Omega$. -/
lemma bcfZeroExtend_one_of_mem {Ω : Set ℂ} {z : ℂ} (hz : z ∈ Ω) :
    bcfZeroExtend (1 : HInftyBanachAlg Ω).val z = 1 := by rw [bcfZeroExtend_of_mem _ hz]; rfl

/-- The coordinate element $z \mapsto z$ in `HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
noncomputable def hInftyCoord : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  toHInftyBanachAlg isBoundedHolomorphicOn_id_ball

/-- Explicit construction of `hInftyCoord` via `toHInftyBanachAlg`. -/
lemma hInftyCoord_def : hInftyCoord = toHInftyBanachAlg isBoundedHolomorphicOn_id_ball := rfl

/-- Evaluation of `hInftyCoord` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma coe_hInftyCoord_apply (z : Metric.ball (0 : ℂ) 1) : hInftyCoord.val z = z.val := rfl

/-- Evaluation of `bcfZeroExtend hInftyCoord.1` at points of `Metric.ball (0 : ℂ) 1`. -/
lemma bcfZeroExtend_hInftyCoord_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bcfZeroExtend hInftyCoord.val z = z := by rw [bcfZeroExtend_of_mem _ hz, coe_hInftyCoord_apply]

/-- The supremum norm of `hInftyCoord` equals `1`. -/
lemma norm_hInftyCoord : ‖hInftyCoord‖ = 1 := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦
    coe_hInftyCoord_apply z ▸ (mem_ball_zero_iff.mp z.property).le)
    (le_of_forall_lt_imp_le_of_dense fun r hr1 ↦ ?_)
  rcases le_or_gt r 0 with hr0 | hr0
  · exact hr0.trans (norm_nonneg _)
  · have hrmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]
    exact (Complex.norm_of_nonneg hr0.le).symm.trans_le
      (BoundedContinuousFunction.norm_coe_le_norm hInftyCoord.val ⟨(r : ℂ), hrmem⟩)

/-- The norm of the unit element `1` in `HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` equals `1`. -/
lemma norm_one_hInftyBanachAlg_ball :
    ‖(1 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1))‖ = 1 := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp
  · calc (1 : ℝ)
        = ‖(1 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)).val ⟨0, mem_ball_self zero_lt_one⟩‖ := by
          simp
      _ ≤ ‖(1 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1))‖ :=
          BoundedContinuousFunction.norm_coe_le_norm _ _

/-- Point-evaluation Gelfand character $\delta_z \in \mathfrak{M}(H^\infty_b(\Omega))$ at $z \in
\Omega$, mapping $F \mapsto F(z)$. -/
noncomputable def evalCharacter {Ω : Set ℂ} (z : Ω) :
    characterSpace ℂ (HInftyBanachAlg Ω) where
  val :=
    { toFun := fun F ↦ F.val z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (BoundedContinuousFunction.evalCLM ℂ z).continuous.comp continuous_subtypeVal }
  property := by
    rw [CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Evaluating `evalCharacter` at $F \in H^\infty_b(\Omega)$ returns $F(z)$. -/
@[simp, grind =]
lemma evalCharacter_apply {Ω : Set ℂ} (z : Ω) (F : HInftyBanachAlg Ω) :
    evalCharacter z F = F.val z := rfl

/-- Explicit underlying function formula for `evalCharacter`. -/
lemma evalCharacter_def {Ω : Set ℂ} (z : Ω) :
    (evalCharacter z : HInftyBanachAlg Ω → ℂ) = fun F ↦ F.val z := rfl

/-- Every Gelfand character on $H^\infty_b(B(0, 1))$ is contractive: $\|\varphi(f)\| \le \|f\|$. -/
theorem norm_character_apply_le
    (φ : characterSpace ℂ (HInftyBanachAlg (Metric.ball (0 : ℂ) 1)))
    (f : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ‖φ f‖ ≤ ‖f‖ :=
  spectrum.norm_le_norm_of_mem (WeakDual.CharacterSpace.apply_mem_spectrum φ f)

/-- Weak-$*$ neighborhood basis lemma for the Gelfand character space $\mathfrak{M}(A)$ of a
commutative complex normed algebra $A$: every neighborhood $U$ of $\varphi \in \mathfrak{M}(A)$
contains a basic sublevel neighborhood $\{\psi : \forall j, \|\psi(a_j) - \varphi(a_j)\| < \delta\}$
for some $n \ge 1$, $a_1, \dots, a_n \in A$, and $\delta > 0$. -/
theorem nhds_characterSpace_basis {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    (φ : characterSpace ℂ A) {U : Set (characterSpace ℂ A)} (hU : U ∈ 𝓝 φ) :
    ∃ (n : ℕ) (_ : 0 < n) (a : Fin n → A) (δ : ℝ), 0 < δ ∧
      {ψ : characterSpace ℂ A | ∀ j : Fin n, ‖ψ (a j) - φ (a j)‖ < δ} ⊆ U := by
  classical
  have hemb_wd : Topology.IsEmbedding (fun (x : WeakDual ℂ A) (y : A) ↦ x y) :=
    WeakDual.isWeak.isEmbedding ContinuousLinearMap.coe_injective
  have hemb : Topology.IsEmbedding (fun (ψ : characterSpace ℂ A) (x : A) ↦ ψ x) :=
    hemb_wd.comp Topology.IsEmbedding.subtypeVal
  rw [hemb.nhds_eq_comap, Filter.mem_comap] at hU
  rcases hU with ⟨W, hW_pi, hW_sub⟩
  rw [nhds_pi, Filter.mem_pi] at hW_pi
  rcases hW_pi with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
  have hrad : ∀ x : A, ∃ r : ℝ, 0 < r ∧ Metric.ball (φ x) r ⊆ t x := fun x ↦
    Metric.mem_nhds_iff.mp (ht_nhds x)
  choose r hr_pos hr_sub using hrad
  let J : Finset A := insert 0 hI_fin.toFinset
  have hJ_ne : J.Nonempty := Finset.insert_nonempty 0 _
  let e : Fin J.card ≃ J := (Finset.equivFin J).symm
  obtain ⟨x₀, _, hmin⟩ := J.exists_min_image r hJ_ne
  refine ⟨J.card, Finset.card_pos.mpr hJ_ne, fun j ↦ (e j).val, r x₀, hr_pos x₀, ?_⟩
  intro ψ hψ
  refine hW_sub (ht_sub fun x hx ↦ ?_)
  have hxJ : x ∈ J := Finset.mem_insert_of_mem (hI_fin.mem_toFinset.mpr hx)
  let j : Fin J.card := e.symm ⟨x, hxJ⟩
  have hej : (e j).val = x := by simp [j]
  have hlt : ‖ψ x - φ x‖ < r x := by
    calc ‖ψ x - φ x‖ = ‖ψ (e j).val - φ (e j).val‖ := by rw [hej]
      _ < r x₀ := hψ j
      _ ≤ r x := hmin x hxJ
  exact hr_sub x (by simpa only [Metric.mem_ball, dist_eq_norm] using hlt)

/-- Gelfand's corona equivalence for commutative complex Banach algebras: a map $\mathrm{ev} : X
\to \mathfrak{M}(A)$ has weak-$*$ dense image in the Gelfand character space $\mathfrak{M}(A)$ if
and only if every finite tuple $f_1, \dots, f_n \in A$ ($n \ge 1$) uniformly bounded below on $X$
by $\max_j \|\mathrm{ev}(x)(f_j)\| \ge \delta > 0$ generates the unit ideal $\sum_{j=1}^n f_j g_j =
1$ in $A$. -/
theorem denseRange_eval_iff_corona_bezout {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {X : Type*} (ev : X → characterSpace ℂ A) :
    DenseRange ev ↔
      ∀ (n : ℕ), 0 < n → ∀ (f : Fin n → A) (δ : ℝ), 0 < δ →
        (∀ x : X, ∃ j : Fin n, δ ≤ ‖ev x (f j)‖) →
        ∃ g : Fin n → A, ∑ j : Fin n, f j * g j = 1 := by
  refine ⟨fun hdense n _ f δ hδ hlow ↦ ?_, fun hbezout φ ↦ ?_⟩
  · by_contra hnot
    have htop : Ideal.span (Set.range f) ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Finsupp.mem_span_range_iff_exists_finsupp] at htop
      rcases htop with ⟨c, hc⟩
      apply hnot
      refine ⟨fun j ↦ c j, ?_⟩
      simpa [Finsupp.sum_fintype, mul_comm, smul_eq_mul] using hc
    obtain ⟨M, hM_max, hsub⟩ := (Ideal.span (Set.range f)).exists_le_maximal htop
    let φ : characterSpace ℂ A := M.toCharacterSpace
    have hφ0 : ∀ j : Fin n, φ (f j) = 0 := fun j ↦
      M.toCharacterSpace_apply_eq_zero_of_mem (hsub (Ideal.subset_span ⟨j, rfl⟩))
    have hsub_val : Continuous (Subtype.val : characterSpace ℂ A → WeakDual ℂ A) :=
      continuous_subtypeVal
    have hopen : IsOpen {ψ : characterSpace ℂ A | ∀ j : Fin n, ‖ψ (f j)‖ < δ} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j ↦
        isOpen_lt (continuous_norm.comp (WeakDual.continuous_eval hsub_val (f j)))
          continuous_const
    have hmem : φ ∈ {ψ : characterSpace ℂ A | ∀ j : Fin n, ‖ψ (f j)‖ < δ} := by
      intro j
      rw [hφ0 j, norm_zero]
      exact hδ
    rcases hdense.mem_nhds (hopen.mem_nhds hmem) with ⟨x, hx⟩
    rcases hlow x with ⟨j, hj⟩
    exact (hx j).not_ge hj
  · rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨n, hn, a, δ, hδ, hbasis⟩ := nhds_characterSpace_basis φ hU
    by_contra hdisj
    have hlow : ∀ x : X, ∃ j : Fin n, δ ≤ ‖ev x (a j - algebraMap ℂ A (φ (a j)))‖ := by
      intro x
      by_contra! hall
      have hmem : ev x ∈ {ψ : characterSpace ℂ A | ∀ j : Fin n, ‖ψ (a j) - φ (a j)‖ < δ} := by
        intro j
        have hj := hall j
        rwa [map_sub, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hj
      exact hdisj ⟨ev x, hbasis hmem, x, rfl⟩
    obtain ⟨g, hg⟩ := hbezout n hn (fun j ↦ a j - algebraMap ℂ A (φ (a j))) δ hδ hlow
    have h1 : φ (∑ j : Fin n, (a j - algebraMap ℂ A (φ (a j))) * g j) = 1 := by
      rw [hg, map_one]
    have h0 : φ (∑ j : Fin n, (a j - algebraMap ℂ A (φ (a j))) * g j) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_mul, map_sub, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        sub_self, zero_mul]
    exact one_ne_zero (h1.symm.trans h0)

end HInftyBanachAlgebraAndGelfandEquivalence

section CarlesonCoronaBaseCasesAndSharpness

/-- Explicit (under standard Lean axioms) corona Bézout solution with sharp bound $\delta^{-1}$
whenever a single
coordinate $f_{j_0}$ of an $H^\infty(\Omega)$-tuple satisfies a uniform lower bound
$\|f_{j_0}(z)\| \ge \delta > 0$ on $\Omega$. -/
theorem hasCoronaBezoutSolutionOn_of_exists_uniform_lower_bound {Ω : Set ℂ} {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hhol : ∀ j : Fin n, IsBoundedHolomorphicOn Ω (f j))
    (hlow : ∃ j₀ : Fin n, ∀ z ∈ Ω, δ ≤ ‖f j₀ z‖) :
    HasCoronaBezoutSolutionOn Ω δ⁻¹ f := by
  rcases hlow with ⟨j₀, hj₀⟩
  have hne : ∀ z ∈ Ω, f j₀ z ≠ 0 := fun z hz h0 ↦ by
    have hle := hj₀ z hz; rw [h0, norm_zero] at hle; linarith
  have hinv_le : ∀ z ∈ Ω, ‖(f j₀ z)⁻¹‖ ≤ δ⁻¹ := fun z hz ↦
    (norm_inv _).trans_le (inv_anti₀ hδ (hj₀ z hz))
  have hinv_hol : IsBoundedHolomorphicOn Ω (fun z ↦ (f j₀ z)⁻¹) :=
    isBoundedHolomorphicOn_iff.mpr
      ⟨(hhol j₀).differentiableOn.inv hne, δ⁻¹, inv_nonneg.mpr hδ.le, hinv_le⟩
  refine hasCoronaBezoutSolutionOn_iff.mpr ⟨inv_nonneg.mpr hδ.le,
    fun j z ↦ if j = j₀ then (f j₀ z)⁻¹ else 0, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = j₀
    · simpa only [hj, ↓reduceIte] using hinv_hol
    · simpa only [hj, ↓reduceIte] using isBoundedHolomorphicOn_const Ω 0
  · intro j z hz
    by_cases hj : j = j₀
    · simpa only [hj, ↓reduceIte] using hinv_le z hz
    · simpa only [hj, ↓reduceIte, norm_zero] using inv_nonneg.mpr hδ.le
  · intro z hz
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simpa only [↓reduceIte] using mul_inv_cancel₀ (hne z hz)

/-- standard Lean axioms $n = 1$ base case of Carleson's corona theorem on any subset $\Omega
\subseteq
\mathbb{C}$: every $\delta$-corona $1$-tuple admits a corona Bézout solution with the sharp bound
$\delta^{-1}$. -/
theorem hasCoronaBezoutSolutionOn_fin_one_inv {Ω : Set ℂ} {δ : ℝ} {f : Fin 1 → ℂ → ℂ}
    (hf : IsCoronaTupleOn Ω δ f) :
    HasCoronaBezoutSolutionOn Ω δ⁻¹ f := by
  rcases isCoronaTupleOn_iff.mp hf with ⟨_, hδ, hhol, _, hlow⟩
  refine hasCoronaBezoutSolutionOn_of_exists_uniform_lower_bound hδ hhol ⟨0, fun z hz ↦ ?_⟩
  rcases hlow z hz with ⟨j, hj⟩
  rwa [Fin.eq_zero j] at hj

/-- Characterization (under standard Lean axioms) of units in $H^\infty_b(\Omega)$: an element
$F \in H^\infty_b(\Omega)$ is invertible if and only if $\|F(z)\|$ is uniformly bounded below by a
positive constant $\delta > 0$ on $\Omega$. -/
theorem isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound {Ω : Set ℂ} (F : HInftyBanachAlg Ω) :
    IsUnit F ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ z : Ω, δ ≤ ‖F.val z‖ := by
  constructor
  · intro hF
    rcases isUnit_iff_exists_inv.mp hF with ⟨G, hFG⟩
    have hM_pos : 0 < ‖G.val‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg G.val) zero_lt_one
    refine ⟨(‖G.val‖ + 1)⁻¹, inv_pos.mpr hM_pos, fun z ↦ ?_⟩
    rw [inv_le_iff_one_le_mul₀ hM_pos]
    have hmul : F.val z * G.val z = 1 := congr_arg (fun H : HInftyBanachAlg Ω ↦ H.val z) hFG
    calc (1 : ℝ) = ‖F.val z * G.val z‖ := by rw [hmul, norm_one]
      _ = ‖F.val z‖ * ‖G.val z‖ := norm_mul _ _
      _ ≤ ‖F.val z‖ * (‖G.val‖ + 1) := mul_le_mul_of_nonneg_left
          ((BoundedContinuousFunction.norm_coe_le_norm G.val z).trans (by linarith)) (norm_nonneg _)
  · rintro ⟨δ, hδ, hlow⟩
    obtain ⟨_, g, hg_hol, _, hg_sum⟩ :=
      hasCoronaBezoutSolutionOn_iff.mp
        (hasCoronaBezoutSolutionOn_of_exists_uniform_lower_bound (n := 1) hδ
          (f := fun _ ↦ bcfZeroExtend F.val) (fun _ ↦ isBoundedHolomorphicOn_bcfZeroExtend F)
          ⟨0, fun z hz ↦ by simpa [bcfZeroExtend_of_mem F.val hz] using hlow ⟨z, hz⟩⟩)
    refine isUnit_iff_exists_inv.mpr ⟨toHInftyBanachAlg (hg_hol 0), Subtype.ext ?_⟩
    ext z
    simpa [bcfZeroExtend_of_mem F.val z.property] using hg_sum z.val z.property

/-- Under standard Lean axioms, non-constant $n = 2$ base case on $B(0, 1)$: the pair
$f(z) = (1 / 2 + z / 4,\, z)$ is a $(1 / 4)$-corona tuple on $B(0, 1)$ admitting an explicit corona
Bézout solution with bound $4$. -/
theorem hasCoronaBezoutSolutionOn_nontrivial_pair_ball :
    let f : Fin 2 → ℂ → ℂ := ![fun z ↦ 1 / 2 + z / 4, fun z ↦ z]
    IsCoronaTupleOn (Metric.ball (0 : ℂ) 1) (1 / 4) f ∧
      HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) 4 f := by
  intro f
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hnorm_div : ∀ z : ℂ, ‖z / 4‖ = ‖z‖ / 4 := fun z ↦ by rw [norm_div]; norm_num
  have hhol : ∀ j : Fin 2, IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (f j) := fun j ↦ by
    fin_cases j
    · exact ((isBoundedHolomorphicOn_const _ (1 / 2 : ℂ)).add
        (isBoundedHolomorphicOn_id_ball.mul (isBoundedHolomorphicOn_const _ (4 : ℂ)⁻¹))).congr
          fun z _ ↦ by simp [f, div_eq_mul_inv]
    · exact isBoundedHolomorphicOn_id_ball
  have hlow0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 4 : ℝ) ≤ ‖f 0 z‖ := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsub : ‖(1 / 2 : ℂ)‖ - ‖z / 4‖ ≤ ‖(1 / 2 : ℂ) + z / 4‖ := by
      simpa only [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (1 / 2 : ℂ) (-(z / 4))
    change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℂ) + z / 4‖
    linarith [hnorm_div z]
  refine ⟨isCoronaTupleOn_iff.mpr ⟨by decide, by norm_num, hhol, ?_,
    fun z hz ↦ ⟨0, hlow0 z hz⟩⟩, ?_⟩
  · intro j z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    fin_cases j
    · change ‖(1 / 2 : ℂ) + z / 4‖ ≤ 1
      linarith [norm_add_le (1 / 2 : ℂ) (z / 4), hnorm_div z]
    · exact hz1.le
  · simpa only [one_div, inv_inv] using
      hasCoronaBezoutSolutionOn_of_exists_uniform_lower_bound
        (by norm_num : (0 : ℝ) < 1 / 4) hhol ⟨0, hlow0⟩

/-- Hypothesis-sharpness counterexample (dropping the uniform lower bound $\delta > 0$):
$f_0(z) = (1 - z) / 2$ is bounded holomorphic on $B(0, 1)$ with $\|f_0(z)\| \le 1$ and pointwise
nonvanishing $f_0(z) \ne 0$ everywhere on $B(0, 1)$, yet admits no corona Bézout solution for any
bound $C$. -/
theorem not_hasCoronaBezoutSolutionOn_one_sub_div_two_ball :
    let f : Fin 1 → ℂ → ℂ := fun _ z ↦ (1 - z) / 2
    (∀ j, IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (f j)) ∧
      (∀ j, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f j z‖ ≤ 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f 0 z ≠ 0) ∧
      ∀ C : ℝ, ¬ HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) C f := by
  intro f
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    exact (((isBoundedHolomorphicOn_one (Metric.ball (0 : ℂ) 1)).sub
      isBoundedHolomorphicOn_id_ball).mul (isBoundedHolomorphicOn_const _ (2 : ℂ)⁻¹)).congr
        fun z _ ↦ by simp [f, div_eq_mul_inv]
  · intro _ z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have htri : ‖(1 : ℂ) - z‖ ≤ 1 + ‖z‖ := by
      simpa only [norm_one] using norm_sub_le (1 : ℂ) z
    change ‖(1 - z) / 2‖ ≤ 1
    rw [norm_div, hnorm2]
    linarith
  · intro z hz h0
    have h1 : (1 : ℂ) - z = 0 :=
      (div_eq_zero_iff.mp (h0 : (1 - z) / (2 : ℂ) = 0)).resolve_right (by norm_num)
    have hz1 : z = 1 := (sub_eq_zero.mp h1).symm
    subst hz1; simp at hz
  · intro C hsol
    rcases hasCoronaBezoutSolutionOn_iff.mp hsol with ⟨hC, g, _, hg_le, hg_sum⟩
    have hC2_pos : 0 < C + 2 := by linarith
    let r : ℝ := 1 - 1 / (C + 2)
    have hdiv_le : 1 / (C + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_lt : r < 1 := by dsimp only [r]; linarith [one_div_pos.mpr hC2_pos]
    have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]
    have hsum : ((1 : ℂ) - (r : ℂ)) / 2 * g 0 (r : ℂ) = 1 := by
      simpa only [Fin.sum_univ_one, f] using hg_sum (r : ℂ) hr_mem
    have hsub : (1 : ℂ) - (r : ℂ) = ((1 / (C + 2) : ℝ) : ℂ) := by
      dsimp only [r]; push_cast; ring
    have hnorm_f : ‖((1 : ℂ) - (r : ℂ)) / 2‖ = 1 / (2 * (C + 2)) := by
      rw [hsub, norm_div, Complex.norm_of_nonneg (one_div_nonneg.mpr hC2_pos.le),
        hnorm2, div_div, mul_comm]
    have h1 : (1 : ℝ) ≤ C / (2 * (C + 2)) := by
      calc (1 : ℝ) = ‖(((1 : ℂ) - (r : ℂ)) / 2) * g 0 (r : ℂ)‖ := by rw [hsum, norm_one]
        _ = ‖((1 : ℂ) - (r : ℂ)) / 2‖ * ‖g 0 (r : ℂ)‖ := norm_mul _ _
        _ ≤ (1 / (2 * (C + 2))) * C := by
            rw [hnorm_f]
            exact mul_le_mul_of_nonneg_left (hg_le 0 (r : ℂ) hr_mem) (by positivity)
        _ = C / (2 * (C + 2)) := by ring
    have hmul : 2 * (C + 2) ≤ C := by
      simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < 2 * (C + 2))).mp h1
    linarith

/-- Hypothesis-sharpness counterexample (common zero for a non-constant $n = 2$ tuple on
$B(0, 1)$): $f(z) = (z,\, z^2)$ satisfies $\|f_j(z)\| \le 1$ in $H^\infty(B(0, 1))$ yet vanishes at
$z = 0$ and admits no corona Bézout solution. -/
theorem not_hasCoronaBezoutSolutionOn_id_sq_ball :
    let f : Fin 2 → ℂ → ℂ := ![fun z ↦ z, fun z ↦ z ^ 2]
    (∀ j, IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (f j)) ∧
      (∀ j, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f j z‖ ≤ 1) ∧
      ∀ C : ℝ, ¬ HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) C f := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact isBoundedHolomorphicOn_id_ball
    · exact (isBoundedHolomorphicOn_id_ball.mul isBoundedHolomorphicOn_id_ball).congr
        fun z _ ↦ sq z
  · intro j z hz
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    fin_cases j
    · exact hz1
    · change ‖z ^ 2‖ ≤ 1; rw [norm_pow]; nlinarith [norm_nonneg z]
  · intro C hsol
    rcases hasCoronaBezoutSolutionOn_iff.mp hsol with ⟨_, g, _, _, hg_sum⟩
    simpa [f, Fin.sum_univ_two] using hg_sum 0 (mem_ball_self zero_lt_one)

/-- Hypothesis-sharpness counterexample (dropping $n > 0$): an empty tuple
`f : Fin 0 → ℂ → ℂ` admits no corona Bézout solution on $B(0, 1)$ for any bound $C$. -/
theorem not_hasCoronaBezoutSolutionOn_fin_zero_ball (f : Fin 0 → ℂ → ℂ) (C : ℝ) :
    ¬ HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) C f := by
  intro hsol
  rcases hasCoronaBezoutSolutionOn_iff.mp hsol with ⟨_, _, _, _, hg_sum⟩
  simpa using hg_sum 0 (mem_ball_self zero_lt_one)

end CarlesonCoronaBaseCasesAndSharpness

section CarlesonCoronaTheoremAndConsequences

/-- **Carleson's corona theorem** (Carleson 1962, *Ann. of Math.* 76, 547–559): for every integer
$n \ge 1$ and every $\delta > 0$, there exists a finite norm bound $C \ge 0$ such that every
$\delta$-corona $n$-tuple $f = (f_1, \dots, f_n)$ on the open unit disc $B(0, 1)$ admits a corona
Bézout solution $g_1, \dots, g_n \in H^\infty(B(0, 1))$ with $\|g_j(z)\| \le C$ and
$\sum_{j=1}^n f_j(z) g_j(z) = 1$ on $B(0, 1)$. -/
theorem carleson_corona_ball {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn (Metric.ball (0 : ℂ) 1) δ f →
        HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) C f :=
  carleson_corona_ball_proved hn hδ

/-- Carleson's corona theorem on the upper half-plane $\mathbb{H}$, deduced from
`carleson_corona_ball` via conformal Cayley pullback and pushforward. -/
theorem carleson_corona_upperHalfPlaneSet {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ F : Fin n → ℂ → ℂ, IsCoronaTupleOn UpperHalfPlane.upperHalfPlaneSet δ F →
        HasCoronaBezoutSolutionOn UpperHalfPlane.upperHalfPlaneSet C F := by
  obtain ⟨C, hC0, hdisk⟩ := carleson_corona_ball hn hδ
  refine ⟨C, hC0, fun F hF ↦ ?_⟩
  rw [hasCoronaBezoutSolutionOn_upperHalfPlaneSet_iff_ball]
  exact hdisk (fun j ↦ cayleyPullbackToDisk (F j))
    (isCoronaTupleOn_cayleyPullbackToDisk_iff.mpr hF)

/-- Rescaled Carleson corona theorem on $B(0, 1)$: for any $n \ge 1$ and any
$f_1, \dots, f_n \in H^\infty(B(0, 1))$ satisfying $\max_{1 \le j \le n} \|f_j(z)\| \ge \delta > 0$
on $B(0, 1)$ (without assuming $\|f_j(z)\| \le 1$), there exist
$g_1, \dots, g_n \in H^\infty(B(0, 1))$ such that $\sum_{j=1}^n f_j(z) g_j(z) = 1$ for all
$z \in B(0, 1)$. -/
theorem carleson_corona_ball_rescaled {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {f : Fin n → ℂ → ℂ}
    (hhol : ∀ j : Fin n, IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (f j))
    (hlow : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∃ j : Fin n, δ ≤ ‖f j z‖) :
    ∃ g : Fin n → ℂ → ℂ,
      (∀ j : Fin n, IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (g j)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∑ j : Fin n, f j z * g j z = 1 :=
  exists_bezout_of_forall_isCoronaTupleOn hn hδ hhol hlow fun δ' hδ' f' hf' ↦ by
    obtain ⟨C, _, hsol⟩ := carleson_corona_ball hn hδ'
    exact ⟨C, hsol f' hf'⟩

/-- Rescaled Carleson corona theorem on the upper half-plane $\mathbb{H}$: for any $n \ge 1$ and
any $F_1, \dots, F_n \in H^\infty(\mathbb{H})$ satisfying $\max_{1 \le j \le n} \|F_j(z)\| \ge
\delta > 0$ on $\mathbb{H}$, there exist $G_1, \dots, G_n \in H^\infty(\mathbb{H})$ such that
$\sum_{j=1}^n F_j(z) G_j(z) = 1$ for all $z \in \mathbb{H}$. -/
theorem carleson_corona_upperHalfPlaneSet_rescaled {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {F : Fin n → ℂ → ℂ}
    (hhol : ∀ j : Fin n, IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (F j))
    (hlow : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ∃ j : Fin n, δ ≤ ‖F j z‖) :
    ∃ G : Fin n → ℂ → ℂ,
      (∀ j : Fin n, IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (G j)) ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ∑ j : Fin n, F j z * G j z = 1 :=
  exists_bezout_of_forall_isCoronaTupleOn hn hδ hhol hlow fun δ' hδ' F' hF' ↦ by
    obtain ⟨C, _, hsol⟩ := carleson_corona_upperHalfPlaneSet hn hδ'
    exact ⟨C, hsol F' hF'⟩

/-- Banach-algebra corona theorem in `HInftyBanachAlg` on $B(0, 1)$: every $n$-tuple
$F_1, \dots, F_n \in H^\infty_b(B(0, 1))$ ($n \ge 1$) bounded below on $B(0, 1)$ by
$\max_j \|F_j(z)\| \ge \delta > 0$ generates the unit ideal $\sum_{j=1}^n F_j G_j = 1$ in
$H^\infty_b(B(0, 1))$. -/
theorem carleson_corona_HInftyBanachAlg_ball {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (F : Fin n → HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hlow : ∀ z : Metric.ball (0 : ℂ) 1, ∃ j : Fin n, δ ≤ ‖(F j).val z‖) :
    ∃ G : Fin n → HInftyBanachAlg (Metric.ball (0 : ℂ) 1), ∑ j : Fin n, F j * G j = 1 := by
  have hlow_ext : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∃ j : Fin n, δ ≤ ‖bcfZeroExtend (F j).val z‖ := fun z hz ↦ by
    rcases hlow ⟨z, hz⟩ with ⟨j, hj⟩
    exact ⟨j, by rwa [bcfZeroExtend_of_mem (F j).val hz]⟩
  obtain ⟨g, hg_hol, hg_sum⟩ := carleson_corona_ball_rescaled hn hδ
    (fun j ↦ isBoundedHolomorphicOn_bcfZeroExtend (F j)) hlow_ext
  refine ⟨fun j ↦ toHInftyBanachAlg (hg_hol j), Subtype.ext ?_⟩
  ext z
  have hsum := hg_sum z.val z.property
  simp only [bcfZeroExtend_of_mem _ z.property] at hsum
  simpa [AddSubmonoidClass.coe_finsetSum] using hsum

/-- Unit-ideal characterization in $H^\infty_b(B(0, 1))$: a finite tuple
$F_1, \dots, F_n \in H^\infty_b(B(0, 1))$ ($n \ge 1$) generates the unit ideal $\top$ if and only
if $\max_{1 \le j \le n} \|F_j(z)\| \ge \delta$ uniformly on $B(0, 1)$ for some $\delta > 0$. -/
theorem ideal_span_eq_top_iff_exists_pos_lower_bound_ball {n : ℕ} (hn : 0 < n)
    (F : Fin n → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    Ideal.span (Set.range F) = ⊤ ↔
      ∃ δ : ℝ, 0 < δ ∧
        ∀ z : Metric.ball (0 : ℂ) 1, ∃ j : Fin n, δ ≤ ‖(F j).val z‖ := by
  constructor
  · intro htop
    rw [Ideal.eq_top_iff_one, Finsupp.mem_span_range_iff_exists_finsupp] at htop
    rcases htop with ⟨c, hc⟩
    have hsum : ∑ j : Fin n, F j * c j = 1 := by
      simpa [Finsupp.sum_fintype, mul_comm, smul_eq_mul] using hc
    let M : ℝ := 1 + ∑ j : Fin n, ‖(c j).val‖
    have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ ↦ norm_nonneg (c j).val)
    refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun z ↦ ?_⟩
    by_contra! hall
    have heval : ∑ j : Fin n, (F j).val z * (c j).val z = 1 := by
      have h := congr_arg (fun H : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦ H.val z) hsum
      simpa [AddSubmonoidClass.coe_finsetSum] using h
    have h1 : (1 : ℝ) < 1 := calc
      (1 : ℝ) = ‖∑ j : Fin n, (F j).val z * (c j).val z‖ := by rw [heval, norm_one]
        _ ≤ ∑ j : Fin n, ‖(F j).val z * (c j).val z‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖(F j).val z‖ * ‖(c j).val z‖ := by simp only [norm_mul]
        _ ≤ ∑ j : Fin n, M⁻¹ * ‖(c j).val‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hall j).le (BoundedContinuousFunction.norm_coe_le_norm (c j).val z)
              (norm_nonneg _) (inv_nonneg.mpr hM_pos.le)
        _ = M⁻¹ * ∑ j : Fin n, ‖(c j).val‖ := by rw [← Finset.mul_sum]
        _ < M⁻¹ * M := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) (inv_pos.mpr hM_pos)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    exact lt_irrefl 1 h1
  · rintro ⟨δ, hδ, hlow⟩
    obtain ⟨G, hG⟩ := carleson_corona_HInftyBanachAlg_ball hn hδ F hlow
    rw [Ideal.eq_top_iff_one, ← hG]
    exact Submodule.sum_mem _ fun j _ ↦
      Ideal.mul_mem_right (G j) _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Density of the open unit disc $B(0, 1)$ in the Gelfand maximal ideal space
$\mathfrak{M}(H^\infty_b(B(0, 1)))$: the point-evaluation map $z \mapsto \delta_z$ has weak-$*$
dense range in `characterSpace ℂ (HInftyBanachAlg (Metric.ball (0 : ℂ) 1))`. -/
theorem denseRange_evalCharacter_ball :
    DenseRange (evalCharacter (Ω := Metric.ball (0 : ℂ) 1)) :=
  (denseRange_eval_iff_corona_bezout _).mpr fun _ hn F _ hδ hlow ↦
    carleson_corona_HInftyBanachAlg_ball hn hδ F hlow

end CarlesonCoronaTheoremAndConsequences

end Complex
