module

public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.DiscreteCells

import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.MetricSpace.Polish.GDelta
import TauCeti.Topology.UniformSpace.Completion

/-!
# Dobrowolski–Toruńczyk Discrete-Cells Theorem for Topological Groups

This module proves, under standard Lean axioms, the core topological-group theorem of
Dobrowolski and Toruńczyk (1981): every non-locally-compact completely metrizable topological
group $G \in \mathrm{AR}(\mathfrak{M})$ satisfies Toruńczyk's discrete-cells property
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. Together with Toruńczyk's characterization
of $\ell_2$, this immediately implies the Dobrowolski–Toruńczyk theorem $G \simeq_t \ell_2$ for
non-locally-compact Polish topological groups in $\mathrm{AR}(\mathfrak{M})$.

The proof combines five ingredients:
1. **Raïkov completeness of completely metrizable topological groups**: any completely metrizable
   topological group $G$ embeds as a dense $G_\delta$ subgroup of its Raïkov completion
   `RaikovCompletion G`, which is a Baire space, forcing surjectivity of the embedding via
   $G \cap a G^{-1} \neq \emptyset$ and hence `TopologicalGroup.IsRaikovComplete G`.
2. **Uniformly separated sequences in identity neighborhoods**: equipping $G$ with a compatible
   left-invariant metric $d_L$ via Birkhoff–Kakutani metrization, Raïkov completeness together
   with non-local-compactness yields a $\delta$-separated sequence inside every neighborhood of
   $1$.
3. **Pointed AR contraction**: Borsuk–Dugundji extension supplies a global contraction
   $H : [0, 1] \times G \to G$ from $1$ to $\mathrm{id}_G$ fixing $1$ at all times, which by the
   tube lemma shrinks sufficiently small neighborhoods uniformly inside prescribed balls.
4. **Path-avoiding-compacta lemma**: inductively concatenating contracted right-translates of
   separated sequences produces, for fixed scale separations $(\eta_j)_{j \in \mathbb{N}}$
   depending only on $(G, d_L, H)$ and every compact subset $E \subseteq G$, a continuous curve
   $\gamma : (0, 1] \to G$ with $d_L(1, \gamma(t)) < 2^{-(j+1)}$ and
   $\mathrm{dist}_{d_L}(\gamma(t), E) \ge \eta_j$ on each dyadic interval
   $[2^{-(j+1)}, 2^{-j}]$.
5. **Lipschitz cover-radius perturbation**: taking a $\frac{1}{2}$-Lipschitz positive cover
   radius $r : G \to (0, 1/2]$ subordinate to an open cover $\mathcal{U}$ and recursively setting
   $g_n(z) = f_n(z) \cdot \gamma_n(r(f_n(z)))$ where $\gamma_n$ avoids
   $f_n(Q)^{-1} \cdot \bigcup_{m < n} g_m(Q)$ produces $\mathcal{U}$-close continuous maps whose
   ranges form a discrete family in $G$.

## Main declarations

- `TopologicalSpace.isRaikovComplete_of_isCompletelyMetrizableSpace`: every completely metrizable
  topological group is Raïkov-complete (`TopologicalGroup.IsRaikovComplete`).
- `TopologicalSpace.exists_separated_seq_in_nhds_one`: every neighborhood of $1$ in a
  non-locally-compact completely metrizable topological group equipped with a compatible metric
  inducing the left uniformity contains a uniformly separated sequence.
- `TopologicalSpace.exists_contraction_of_isAbsoluteRetractForMetrizable`: every pointed space in
  `TopologicalSpace.IsAbsoluteRetractForMetrizable` admits a continuous global contraction
  $H : [0, 1] \times X \to X$ from the basepoint $x_0$ to $\mathrm{id}_X$ fixing $x_0$.
- `TopologicalSpace.exists_curve_avoiding_isCompact`: dyadic curves $\gamma : (0, 1] \to G$
  staying arbitrarily close to $1$ while avoiding any prescribed compact set $E \subseteq G$ at
  uniform scales $(\eta_j)_{j \in \mathbb{N}}$ depending only on $(G, d_L)$.
- `TopologicalSpace.hasTorunczykDiscreteCellsProperty_of_topologicalGroup`: every
  non-locally-compact completely metrizable topological group belonging to
  `TopologicalSpace.IsAbsoluteRetractForMetrizable` satisfies
  `TopologicalSpace.HasTorunczykDiscreteCellsProperty`.
- `TopologicalSpace.hasTorunczykDiscreteCellsProperty_of_topologicalAddGroup`: additive
  counterpart for non-locally-compact completely metrizable additive topological groups in
  `TopologicalSpace.IsAbsoluteRetractForMetrizable`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Pointwise Uniformity

universe u

namespace TopologicalSpace

/-! ### 1. Raïkov Completeness and Separated Sequences -/

section RaikovAndSeparated

/-- Every completely metrizable topological group is Raïkov-complete, i.e. complete with respect
to its two-sided uniformity `IsTopologicalGroup.twoSidedUniformSpace`. -/
theorem isRaikovComplete_of_isCompletelyMetrizableSpace
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsCompletelyMetrizableSpace G] :
    TopologicalGroup.IsRaikovComplete G := by
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  have hfirstG : FirstCountableTopology G := inferInstance
  have hcg_one : (𝓝 (1 : RaikovCompletion G)).IsCountablyGenerated := by
    change @IsCountablyGenerated (UniformSpace.Completion G)
      (@nhds (UniformSpace.Completion G) _
        (@UniformSpace.Completion.coe' G (IsTopologicalGroup.twoSidedUniformSpace G) (1 : G)))
    exact (@UniformSpace.Completion.isCountablyGenerated_nhds_coe_iff G
      (IsTopologicalGroup.twoSidedUniformSpace G) (1 : G)).mpr inferInstance
  have hcg_unif : (𝓤 (RaikovCompletion G)).IsCountablyGenerated := by
    obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 (1 : RaikovCompletion G))
    have hbas :
        𝓤[IsTopologicalGroup.twoSidedUniformSpace (RaikovCompletion G)].HasBasis
          (fun _ : ℕ ↦ True)
          (fun n ↦ { p : RaikovCompletion G × RaikovCompletion G |
            p.1⁻¹ * p.2 ∈ U n ∧ p.2 * p.1⁻¹ ∈ U n }) := by
      refine ⟨fun s ↦ ?_⟩
      rw [IsTopologicalGroup.mem_uniformity_twoSided_iff]
      constructor
      · rintro ⟨V, hV, hVs⟩
        obtain ⟨n, -, hnV⟩ := hU.toHasBasis.mem_iff.mp hV
        exact ⟨n, trivial, fun p hp ↦ hVs ⟨hnV hp.1, hnV hp.2⟩⟩
      · rintro ⟨n, -, hns⟩
        exact ⟨U n, hU.mem n, hns⟩
    have hcg2 :
        𝓤[IsTopologicalGroup.twoSidedUniformSpace (RaikovCompletion G)].IsCountablyGenerated :=
      hbas.isCountablyGenerated
    rwa [RaikovCompletion.twoSidedUniformSpace_eq G] at hcg2
  have _ : IsCompletelyMetrizableSpace (RaikovCompletion G) :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  have _ : BaireSpace (RaikovCompletion G) := inferInstance
  let e : G ≃ₜ Set.range (RaikovCompletion.coeHom G) :=
    (RaikovCompletion.isEmbedding_coeHom G).toHomeomorph
  have _ : IsCompletelyMetrizableSpace (Set.range (RaikovCompletion.coeHom G)) :=
    e.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  have hdense : Dense (Set.range (RaikovCompletion.coeHom G)) :=
    RaikovCompletion.denseRange_coeHom G
  have hGδ : IsGδ (Set.range (RaikovCompletion.coeHom G)) :=
    TauCeti.isGδ_of_isCompletelyMetrizableSpace (by rw [hdense.closure_eq]; exact IsGδ.univ)
  have hsurj : Function.Surjective (RaikovCompletion.coeHom G) := by
    intro a
    let φ : RaikovCompletion G ≃ₜ RaikovCompletion G :=
      (Homeomorph.inv (RaikovCompletion G)).trans (Homeomorph.mulLeft a)
    have hres₁ : Set.range (RaikovCompletion.coeHom G) ∈ residual (RaikovCompletion G) :=
      residual_of_dense_Gδ hGδ hdense
    have hpre_eq : φ ⁻¹' Set.range (RaikovCompletion.coeHom G) =
        (φ.symm '' Set.range (RaikovCompletion.coeHom G)) := by
      ext x
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨RaikovCompletion.coeHom G g, ⟨g, rfl⟩, by rw [hg, φ.symm_apply_apply]⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, by rw [φ.apply_symm_apply]⟩
    have hres₂ : φ ⁻¹' Set.range (RaikovCompletion.coeHom G) ∈ residual (RaikovCompletion G) := by
      refine residual_of_dense_Gδ (hGδ.preimage φ.continuous) ?_
      rw [hpre_eq]
      exact φ.symm.surjective.denseRange.dense_image φ.symm.continuous hdense
    have hdense_inter :
        Dense (Set.range (RaikovCompletion.coeHom G) ∩
          (φ ⁻¹' Set.range (RaikovCompletion.coeHom G))) :=
      dense_of_mem_residual (Filter.inter_mem hres₁ hres₂)
    obtain ⟨y, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := hdense_inter.nonempty
    refine ⟨g₂ * g₁, ?_⟩
    have hφy : a * y⁻¹ = RaikovCompletion.coeHom G g₂ := hg₂.symm
    calc
      RaikovCompletion.coeHom G (g₂ * g₁)
          = RaikovCompletion.coeHom G g₂ * RaikovCompletion.coeHom G g₁ := map_mul _ _ _
      _ = (a * y⁻¹) * y := by rw [← hφy, hg₁]
      _ = a := by simp
  refine ⟨?_⟩
  rw [completeSpace_iff_isComplete_range (RaikovCompletion.isUniformInducing_coeHom G),
    hsurj.range_eq]
  exact isComplete_univ

private lemma exists_separated_seq_of_not_totallyBounded {X : Type u} [MetricSpace X] {W : Set X}
    (hnot : ¬ TotallyBounded W) :
    ∃ δ > (0 : ℝ), ∃ b : ℕ → X, (∀ k, b k ∈ W) ∧ ∀ i j, i ≠ j → δ ≤ dist (b i) (b j) := by
  classical
  rw [Metric.totallyBounded_iff] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hnotcov⟩ := hnot
  have hstep : ∀ (n : ℕ) (f : Fin n → X), ∃ x ∈ W, ∀ i : Fin n, δ ≤ dist x (f i) := by
    intro n f
    have hsub : ¬ W ⊆ ⋃ y ∈ Set.range f, Metric.ball y δ :=
      hnotcov (Set.range f) (Set.finite_range f)
    rw [Set.not_subset] at hsub
    obtain ⟨x, hxW, hxnot⟩ := hsub
    refine ⟨x, hxW, fun i ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hxnot (Set.mem_iUnion₂.mpr ⟨f i, ⟨i, rfl⟩, by simpa [Metric.mem_ball] using hlt⟩)
  let seq : (n : ℕ) → { f : Fin n → X // (∀ i, f i ∈ W) ∧
      ∀ i j : Fin n, i ≠ j → δ ≤ dist (f i) (f j) } :=
    Nat.rec ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩ fun n prev ↦
      let h := hstep n prev.val
      let x := h.choose
      let hxW := h.choose_spec.1
      let hdist := h.choose_spec.2
      ⟨Fin.snoc prev.val x,
        fun i ↦ Fin.lastCases (by simpa using hxW) (fun j ↦ by simpa using prev.property.1 j) i,
        fun i j hij ↦ by
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => exact absurd rfl hij
            | cast j' => simpa using hdist j'
          | cast i' =>
            induction j using Fin.lastCases with
            | last =>
              rw [Fin.snoc_castSucc, Fin.snoc_last, dist_comm]
              exact hdist i'
            | cast j' =>
              simp only [Fin.snoc_castSucc]
              exact prev.property.2 i' j' fun heq ↦ hij (congrArg Fin.castSucc heq)⟩
  have hcompat : ∀ n (i : Fin n), (seq (n + 1)).val i.castSucc = (seq n).val i := fun n i ↦ by
    simp [seq, Fin.snoc_castSucc]
  have hcompat_le : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (seq n).val ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ = (seq m).val i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      exact (hcompat k ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩).trans (ih i)
  refine ⟨δ, hδ, fun k ↦ (seq (k + 1)).val (Fin.last k),
    fun k ↦ (seq (k + 1)).property.1 (Fin.last k), ?_⟩
  intro i j hij
  wlog hlt : i < j generalizing i j
  · rw [dist_comm]
    exact this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hi_eq : (seq (j + 1)).val ⟨i, Nat.lt_succ_of_lt hlt⟩ = (seq (i + 1)).val (Fin.last i) :=
    hcompat_le (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hlt)) (Fin.last i)
  dsimp only
  rw [← hi_eq]
  exact (seq (j + 1)).property.2 ⟨i, Nat.lt_succ_of_lt hlt⟩ (Fin.last j)
    (by simp [Fin.ext_iff, ne_of_lt hlt])

/-- In a non-locally-compact completely metrizable topological group $G$ equipped with a compatible
metric inducing the left uniformity `IsTopologicalGroup.leftUniformSpace`, every neighborhood $V$
of $1$ contains a uniformly separated sequence $(b_k)_{k \in \mathbb{N}}$ with separation
$\delta > 0$. -/
theorem exists_separated_seq_in_nhds_one
    (G : Type u) [Group G] [mL : MetricSpace G] [IsTopologicalGroup G]
    [IsCompletelyMetrizableSpace G] (hnotLC : ¬ LocallyCompactSpace G)
    (hmL_unif : mL.toUniformSpace = IsTopologicalGroup.leftUniformSpace G)
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ δ > (0 : ℝ), ∃ b : ℕ → G, (∀ k, b k ∈ V) ∧
      ∀ i j, i ≠ j → δ ≤ dist (b i) (b j) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  let W : Set G := Metric.ball (1 : G) r ∩ (Metric.ball (1 : G) r)⁻¹
  have hW_nhds : W ∈ 𝓝 (1 : G) :=
    Filter.inter_mem (Metric.ball_mem_nhds 1 hr_pos)
      (inv_mem_nhds_one G (Metric.ball_mem_nhds 1 hr_pos))
  have hW_symm : W⁻¹ = W := by
    ext x
    simp [W, and_comm]
  have hW_sub : W ⊆ V := (Set.inter_subset_left.trans Metric.ball_subset_closedBall).trans hr_sub
  have hnotTB : ¬ TotallyBounded W := by
    intro hTB_L
    have hTB_left : @TotallyBounded G (IsTopologicalGroup.leftUniformSpace G) W := by
      rwa [← hmL_unif]
    have hTB_right : @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) W := by
      let e := UniformEquiv.inv G
      have hiff :=
        @totallyBounded_image_iff G G (IsTopologicalGroup.rightUniformSpace G)
          (IsTopologicalGroup.leftUniformSpace G) e W
          (@UniformEquiv.isUniformInducing G G (IsTopologicalGroup.rightUniformSpace G)
            (IsTopologicalGroup.leftUniformSpace G) e)
      refine hiff.mp ?_
      have himg : e '' W = W⁻¹ := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          change (y⁻¹)⁻¹ ∈ W
          simpa using hy
        · intro hx
          exact ⟨x⁻¹, hx, inv_inv x⟩
      rwa [himg, hW_symm]
    have hTB_two : @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) W := by
      rw [@totallyBounded_iff_ultrafilter G (IsTopologicalGroup.twoSidedUniformSpace G)]
      rw [@totallyBounded_iff_ultrafilter G (IsTopologicalGroup.leftUniformSpace G)] at hTB_left
      rw [@totallyBounded_iff_ultrafilter G (IsTopologicalGroup.rightUniformSpace G)] at hTB_right
      intro f hf
      refine ⟨(hTB_left f hf).1, ?_⟩
      rw [IsTopologicalGroup.twoSidedUniformSpace_eq_inf]
      exact le_inf (hTB_left f hf).2 (hTB_right f hf).2
    have hRaikov : TopologicalGroup.IsRaikovComplete G :=
      isRaikovComplete_of_isCompletelyMetrizableSpace G
    have hK_comp : IsCompact (closure W) := by
      let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
      have _ : CompleteSpace G := hRaikov.completeSpace_twoSided
      exact isCompact_iff_totallyBounded_isComplete.mpr
        ⟨hTB_two.closure, isClosed_closure.isComplete⟩
    have hK_nhds : closure W ∈ 𝓝 (1 : G) := Filter.mem_of_superset hW_nhds subset_closure
    have hWLC : WeaklyLocallyCompactSpace G := ⟨fun x ↦ by
      refine ⟨(Homeomorph.mulLeft x) '' closure W, hK_comp.image (Homeomorph.mulLeft x).continuous,
        ?_⟩
      have hmap : Filter.map (Homeomorph.mulLeft x) (𝓝 (1 : G)) = 𝓝 x := by simp
      rw [← hmap]
      exact Filter.image_mem_map hK_nhds⟩
    exact hnotLC WeaklyLocallyCompactSpace.locallyCompactSpace
  obtain ⟨δ, hδ, b, hbW, hbsep⟩ := exists_separated_seq_of_not_totallyBounded hnotTB
  exact ⟨δ, hδ, b, fun k ↦ hW_sub (hbW k), fun i j hij ↦ hbsep i j hij⟩

end RaikovAndSeparated

/-! ### 2. Compact Separation and AR Contraction to the Identity -/

section ContractionAndCompactSeparation

private lemma exists_index_forall_le_dist_of_isCompact {X : Type u} [MetricSpace X]
    {δ : ℝ} (hδ : 0 < δ) {b : ℕ → X} (hsep : ∀ i j, i ≠ j → δ ≤ dist (b i) (b j))
    {K : Set X} (hK : IsCompact K) :
    ∃ k : ℕ, ∀ w ∈ K, δ / 4 ≤ dist (b k) w := by
  obtain ⟨F, hFcov⟩ := hK.elim_finite_subcover (fun y : X ↦ Metric.ball y (δ / 8))
    (fun _ ↦ Metric.isOpen_ball) fun y _ ↦
      Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (by positivity)⟩
  have hsubsing : ∀ y : X, { k : ℕ | dist (b k) y < 3 * δ / 8 }.Subsingleton := by
    intro y i hi j hj
    change dist (b i) y < 3 * δ / 8 at hi
    change dist (b j) y < 3 * δ / 8 at hj
    by_contra hij
    have h1 := hsep i j hij
    have h2 : dist (b i) (b j) ≤ dist (b i) y + dist y (b j) := dist_triangle (b i) y (b j)
    rw [dist_comm y (b j)] at h2
    linarith
  let bad : Set ℕ := ⋃ y ∈ F, { k : ℕ | dist (b k) y < 3 * δ / 8 }
  have hbad_fin : bad.Finite := F.finite_toSet.biUnion fun y _ ↦ (hsubsing y).finite
  have hne : (Set.univ \ bad).Nonempty := (Set.infinite_univ.sdiff hbad_fin).nonempty
  obtain ⟨k, -, hk_notbad⟩ := hne
  refine ⟨k, fun w hwK ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hyF, hwy⟩ := Set.mem_iUnion₂.mp (hFcov hwK)
  have hwy' : dist w y < δ / 8 := by simpa [Metric.mem_ball] using hwy
  have hky : dist (b k) y < 3 * δ / 8 := by
    have htri := dist_triangle (b k) w y
    linarith
  exact hk_notbad (Set.mem_iUnion₂.mpr ⟨y, hyF, hky⟩)

/-- Every pointed space $X$ (in particular, any topological group at its identity $1$) belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable` admits a continuous global contraction
$H : [0, 1] \times X \to X$ from the basepoint $x_0$ to $\mathrm{id}_X$ fixing $x_0$ at all times
$t \in [0, 1]$. -/
theorem exists_contraction_of_isAbsoluteRetractForMetrizable
    {X : Type u} [TopologicalSpace X] (hAR : IsAbsoluteRetractForMetrizable X) (x₀ : X) :
    ∃ H : C(Set.Icc (0 : ℝ) 1 × X, X),
      (∀ x : X, H (0, x) = x₀) ∧
      (∀ x : X, H (1, x) = x) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, H (t, x₀) = x₀) := by
  classical
  have _ : MetrizableSpace X := hAR.metrizableSpace
  have _ : MetrizableSpace (Set.Icc (0 : ℝ) 1 × X) := inferInstance
  let t0 : Set.Icc (0 : ℝ) 1 := 0
  let t1 : Set.Icc (0 : ℝ) 1 := 1
  let A0 : Set (Set.Icc (0 : ℝ) 1 × X) := {t0} ×ˢ Set.univ
  let A1 : Set (Set.Icc (0 : ℝ) 1 × X) := {t1} ×ˢ Set.univ
  let A2 : Set (Set.Icc (0 : ℝ) 1 × X) := Set.univ ×ˢ {x₀}
  let A : Set (Set.Icc (0 : ℝ) 1 × X) := (A0 ∪ A1) ∪ A2
  have hA0_cl : IsClosed A0 := isClosed_singleton.prod isClosed_univ
  have hA1_cl : IsClosed A1 := isClosed_singleton.prod isClosed_univ
  have hA2_cl : IsClosed A2 := isClosed_univ.prod isClosed_singleton
  have hA_cl : IsClosed A := (hA0_cl.union hA1_cl).union hA2_cl
  let f₀ : Set.Icc (0 : ℝ) 1 × X → X := fun p ↦ if p.1 = t1 then p.2 else x₀
  have hne01 : t0 ≠ t1 := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  have hf₀_A0 : ContinuousOn f₀ A0 := by
    refine (continuousOn_const (c := x₀)).congr fun p hp ↦ ?_
    have hp1 : p.1 = t0 := hp.1
    simp [f₀, hp1, hne01]
  have hf₀_A1 : ContinuousOn f₀ A1 := by
    refine continuous_snd.continuousOn.congr fun p hp ↦ ?_
    have hp1 : p.1 = t1 := hp.1
    simp [f₀, hp1]
  have hf₀_A2 : ContinuousOn f₀ A2 := by
    refine (continuousOn_const (c := x₀)).congr fun p hp ↦ ?_
    have hp2 : p.2 = x₀ := hp.2
    by_cases h : p.1 = t1 <;> simp [f₀, h, hp2]
  have hf₀_cont : ContinuousOn f₀ A :=
    (hf₀_A0.union_of_isClosed hf₀_A1 hA0_cl hA1_cl).union_of_isClosed hf₀_A2
      (hA0_cl.union hA1_cl) hA2_cl
  let f_map : C(A, X) := ⟨fun p ↦ f₀ p.val, continuousOn_iff_continuous_domRestrict.mp hf₀_cont⟩
  obtain ⟨H, hH⟩ := hAR.exists_extension hA_cl f_map
  refine ⟨H, fun x ↦ ?_, fun x ↦ ?_, fun t ↦ ?_⟩
  · have hmem : (t0, x) ∈ A := Or.inl (Or.inl ⟨rfl, trivial⟩)
    have hval : H (t0, x) = f₀ (t0, x) := congr($(hH) ⟨(t0, x), hmem⟩)
    simpa [f₀, t0, hne01] using hval
  · have hmem : (t1, x) ∈ A := Or.inl (Or.inr ⟨rfl, trivial⟩)
    have hval : H (t1, x) = f₀ (t1, x) := congr($(hH) ⟨(t1, x), hmem⟩)
    simpa [f₀, t1] using hval
  · have hmem : (t, x₀) ∈ A := Or.inr ⟨trivial, rfl⟩
    have hval : H (t, x₀) = f₀ (t, x₀) := congr($(hH) ⟨(t, x₀), hmem⟩)
    by_cases h : t = t1 <;> simpa [f₀, h] using hval

private lemma exists_radius_contraction_lt {G : Type u} [Group G] [MetricSpace G]
    (H : C(Set.Icc (0 : ℝ) 1 × G, G))
    (hH_one : ∀ t : Set.Icc (0 : ℝ) 1, H (t, 1) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ρ ≤ ε ∧
      ∀ x : G, dist (1 : G) x < ρ → ∀ t : Set.Icc (0 : ℝ) 1, dist (1 : G) (H (t, x)) < ε := by
  have hopen : IsOpen (H ⁻¹' Metric.ball (1 : G) ε) :=
    Metric.isOpen_ball.preimage H.continuous
  have hsub : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ ({(1 : G)} : Set G) ⊆
      H ⁻¹' Metric.ball (1 : G) ε := by
    rintro ⟨t, x⟩ ⟨-, hx⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simpa [Metric.mem_ball, hH_one t] using hε
  obtain ⟨U, V, -, hV_open, hU_univ, h1V, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ :=
    Metric.isOpen_iff.mp hV_open (1 : G) (h1V (Set.mem_singleton (1 : G)))
  refine ⟨min ρ₀ ε, lt_min hρ₀_pos hε, min_le_right _ _, fun x hx t ↦ ?_⟩
  have hxV : x ∈ V := hρ₀_sub (by
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hx (min_le_left _ _))
  have hmem : (t, x) ∈ H ⁻¹' Metric.ball (1 : G) ε :=
    hUV ⟨hU_univ (Set.mem_univ t), hxV⟩
  simpa [Metric.mem_ball, dist_comm] using hmem

end ContractionAndCompactSeparation

/-! ### 3. Dyadic Path-Avoiding-Compacta Construction -/

section DyadicCurve

private noncomputable def dyadicIndex (t : Set.Ioc (0 : ℝ) 1) : ℕ :=
  Nat.find (exists_pow_lt_of_lt_one t.property.1 (by norm_num : (2⁻¹ : ℝ) < 1)) - 1

private lemma dyadicIndex_spec (t : Set.Ioc (0 : ℝ) 1) :
    (2⁻¹ : ℝ) ^ (dyadicIndex t + 1) < t.val ∧ t.val ≤ (2⁻¹ : ℝ) ^ (dyadicIndex t) := by
  have hex : ∃ n : ℕ, (2⁻¹ : ℝ) ^ n < t.val :=
    exists_pow_lt_of_lt_one t.property.1 (by norm_num : (2⁻¹ : ℝ) < 1)
  set N := Nat.find hex
  have hN_spec : (2⁻¹ : ℝ) ^ N < t.val := Nat.find_spec hex
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, pow_zero] at hN_spec
    linarith [t.property.2]
  have hN_eq : dyadicIndex t + 1 = N := Nat.sub_add_cancel hN_pos
  have hle : t.val ≤ (2⁻¹ : ℝ) ^ (dyadicIndex t) := by
    by_contra hlt
    push Not at hlt
    have hlt' : dyadicIndex t < N := by omega
    exact Nat.find_min hex hlt' hlt
  exact ⟨hN_eq.symm ▸ hN_spec, hle⟩

private lemma dyadicIndex_eq_of_mem {t : Set.Ioc (0 : ℝ) 1} {j : ℕ}
    (hlo : (2⁻¹ : ℝ) ^ (j + 1) < t.val) (hhi : t.val ≤ (2⁻¹ : ℝ) ^ j) :
    dyadicIndex t = j := by
  obtain ⟨hlt', hle'⟩ := dyadicIndex_spec t
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ (dyadicIndex t + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
    linarith
  · have : (2⁻¹ : ℝ) ^ (dyadicIndex t) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
    linarith

private lemma dyadicIndex_pow_half (j : ℕ) :
    dyadicIndex ⟨(2⁻¹ : ℝ) ^ (j + 1), pow_pos (by norm_num) _,
      pow_le_one₀ (by norm_num) (by norm_num)⟩ = j + 1 := by
  refine dyadicIndex_eq_of_mem ?_ le_rfl
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self (j + 1))

private structure SeparatedScale (G : Type u) [Group G] [MetricSpace G] where
  ρ : ℝ
  hρ : 0 < ρ
  δ : ℝ
  hδ : 0 < δ
  b : ℕ → G
  hb_ball : ∀ k, dist (1 : G) (b k) < ρ
  hb_sep : ∀ i j, i ≠ j → δ ≤ dist (b i) (b j)

private lemma exists_separated_scale_tower
    (G : Type u) [Group G] [mL : MetricSpace G] [IsTopologicalGroup G]
    [IsCompletelyMetrizableSpace G] (hnotLC : ¬ LocallyCompactSpace G)
    (hmL_unif : mL.toUniformSpace = IsTopologicalGroup.leftUniformSpace G)
    (H : C(Set.Icc (0 : ℝ) 1 × G, G))
    (hHone : ∀ t : Set.Icc (0 : ℝ) 1, H (t, 1) = 1) :
    ∃ scale : ℕ → SeparatedScale G,
      (∀ (j : ℕ) (x : G), dist (1 : G) x < (scale j).ρ →
        ∀ s : Set.Icc (0 : ℝ) 1, dist (1 : G) (H (s, x)) < (2⁻¹ : ℝ) ^ (j + 2)) ∧
      (∀ (j : ℕ) (y : G), dist (1 : G) y < (scale (j + 1)).ρ →
        ∀ s : Set.Icc (0 : ℝ) 1, dist (1 : G) (H (s, y)) < (scale j).δ / 8) := by
  let shrink : ∀ ε : ℝ, 0 < ε → { ρ : ℝ // 0 < ρ ∧ ρ ≤ ε ∧
      ∀ x : G, dist (1 : G) x < ρ → ∀ s : Set.Icc (0 : ℝ) 1, dist (1 : G) (H (s, x)) < ε } :=
    fun ε hε ↦
      let h := exists_radius_contraction_lt H hHone hε
      ⟨h.choose, h.choose_spec⟩
  let pickScale : ∀ ρ : ℝ, 0 < ρ → SeparatedScale G := fun ρ hρ ↦
    let h := exists_separated_seq_in_nhds_one G hnotLC hmL_unif (Metric.ball_mem_nhds (1 : G) hρ)
    { ρ := ρ
      hρ := hρ
      δ := h.choose
      hδ := h.choose_spec.1
      b := h.choose_spec.2.choose
      hb_ball := fun k ↦ by
        have hk := h.choose_spec.2.choose_spec.1 k
        rw [Metric.mem_ball, dist_comm] at hk
        exact hk
      hb_sep := h.choose_spec.2.choose_spec.2 }
  let scale : ℕ → SeparatedScale G :=
    Nat.rec
      (let s₀ := shrink ((2⁻¹ : ℝ) ^ 2) (by positivity)
       pickScale s₀.val s₀.property.1)
      (fun j prev ↦
        let ε := min ((2⁻¹ : ℝ) ^ (j + 3)) (prev.δ / 8)
        have hε : 0 < ε := lt_min (by positivity) (by linarith [prev.hδ])
        let s := shrink ε hε
        pickScale s.val s.property.1)
  refine ⟨scale, fun j x hx s ↦ ?_, fun j y hy s ↦ ?_⟩
  · cases j with
    | zero => exact (shrink ((2⁻¹ : ℝ) ^ 2) (by positivity)).property.2.2 x hx s
    | succ j =>
      let prev := scale j
      let ε := min ((2⁻¹ : ℝ) ^ (j + 3)) (prev.δ / 8)
      have hε : 0 < ε := lt_min (by positivity) (by linarith [prev.hδ])
      exact lt_of_lt_of_le ((shrink ε hε).property.2.2 x hx s) (min_le_left _ _)
  · let prev := scale j
    let ε := min ((2⁻¹ : ℝ) ^ (j + 3)) (prev.δ / 8)
    have hε : 0 < ε := lt_min (by positivity) (by linarith [prev.hδ])
    exact lt_of_lt_of_le ((shrink ε hε).property.2.2 y hy s) (min_le_right _ _)

private noncomputable def twoSegmentPath {G : Type u} [Group G] [TopologicalSpace G]
    (H : C(Set.Icc (0 : ℝ) 1 × G, G)) (x y : G) (u : Set.Icc (0 : ℝ) 1) : G :=
  if hu : u.val ≤ (1 : ℝ) / 2 then
    H (⟨2 * u.val, by linarith [u.property.1], by linarith⟩, x) * y
  else
    x * H (⟨2 - 2 * u.val, by linarith [u.property.2], by linarith⟩, y)

private lemma twoSegmentPath_zero {G : Type u} [Group G] [TopologicalSpace G]
    (H : C(Set.Icc (0 : ℝ) 1 × G, G)) (hH0 : ∀ g : G, H (0, g) = 1) (x y : G) :
    twoSegmentPath H x y 0 = y := by
  have hle : ((0 : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 2 := by norm_num
  have h0eq : (⟨2 * ((0 : Set.Icc (0 : ℝ) 1) : ℝ), by norm_num, by norm_num⟩ :
      Set.Icc (0 : ℝ) 1) = 0 := Subtype.ext (by norm_num)
  simp only [twoSegmentPath, dite_eq_left_iff, h0eq, hH0, one_mul]
  exact fun h ↦ absurd hle h

private lemma twoSegmentPath_one {G : Type u} [Group G] [TopologicalSpace G]
    (H : C(Set.Icc (0 : ℝ) 1 × G, G)) (hH0 : ∀ g : G, H (0, g) = 1) (x y : G) :
    twoSegmentPath H x y 1 = x := by
  have hnot : ¬ (((1 : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 2) := by norm_num
  have h0eq : (⟨2 - 2 * ((1 : Set.Icc (0 : ℝ) 1) : ℝ), by norm_num, by norm_num⟩ :
      Set.Icc (0 : ℝ) 1) = 0 := Subtype.ext (by norm_num)
  simp only [twoSegmentPath, dite_eq_right_iff, h0eq, hH0, mul_one]
  exact fun h ↦ absurd h hnot

private lemma continuous_twoSegmentPath {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : C(Set.Icc (0 : ℝ) 1 × G, G)) (hH1 : ∀ g : G, H (1, g) = g)
    (x y : G) : Continuous (twoSegmentPath H x y) := by
  let S₁ : Set (Set.Icc (0 : ℝ) 1) := { u | u.val ≤ (1 : ℝ) / 2 }
  let S₂ : Set (Set.Icc (0 : ℝ) 1) := { u | (1 : ℝ) / 2 ≤ u.val }
  have hS₁_cl : IsClosed S₁ := isClosed_le continuous_subtypeVal continuous_const
  have hS₂_cl : IsClosed S₂ := isClosed_le continuous_const continuous_subtypeVal
  have hcov : S₁ ∪ S₂ = Set.univ := by ext u; simp [S₁, S₂, le_total]
  let f₁ : Set.Icc (0 : ℝ) 1 → G := fun u ↦
    H (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * u.val), x) * y
  let f₂ : Set.Icc (0 : ℝ) 1 → G := fun u ↦
    x * H (Set.projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * u.val), y)
  have hf₁_cont : Continuous f₁ :=
    (H.continuous.comp
      ((continuous_projIcc.comp (continuous_const.mul continuous_subtypeVal)).prodMk
        continuous_const)).mul continuous_const
  have hf₂_cont : Continuous f₂ :=
    continuous_const.mul (H.continuous.comp
      ((continuous_projIcc.comp
        (continuous_const.sub (continuous_const.mul continuous_subtypeVal))).prodMk
        continuous_const))
  have hP_S₁ : ContinuousOn (twoSegmentPath H x y) S₁ := by
    refine hf₁_cont.continuousOn.congr fun u hu ↦ ?_
    change u.val ≤ (1 : ℝ) / 2 at hu
    have hmem : 2 * u.val ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [u.property.1], by linarith⟩
    have hu' : u.val ≤ (2⁻¹ : ℝ) := by linarith
    simp [twoSegmentPath, f₁, hu', Set.projIcc_of_mem zero_le_one hmem]
  have hP_S₂ : ContinuousOn (twoSegmentPath H x y) S₂ := by
    refine hf₂_cont.continuousOn.congr fun u hu ↦ ?_
    change (1 : ℝ) / 2 ≤ u.val at hu
    dsimp only [twoSegmentPath, f₂]
    split_ifs with hle
    · have heq : u.val = (1 : ℝ) / 2 := le_antisymm hle hu
      have hmem1 : (2 : ℝ) * u.val = 1 := by linarith
      have hmem2 : (2 : ℝ) - 2 * u.val = 1 := by linarith
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * u.val) = 1 := by
        ext; simp [hmem2]
      have harg :
          (⟨2 * u.val, by linarith [u.property.1], by linarith⟩ : Set.Icc (0 : ℝ) 1) = 1 :=
        Subtype.ext hmem1
      rw [harg, hproj, hH1, hH1]
    · have hmem : 2 - 2 * u.val ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [u.property.2], by linarith⟩
      rw [Set.projIcc_of_mem zero_le_one hmem]
  rw [← continuousOn_univ, ← hcov]
  exact hP_S₁.union_of_isClosed hP_S₂ hS₁_cl hS₂_cl

private lemma glue_dyadic_paths {X : Type u} [TopologicalSpace X]
    (P : ℕ → Set.Icc (0 : ℝ) 1 → X) (hP_cont : ∀ j, Continuous (P j))
    (hP_match : ∀ j, P j 0 = P (j + 1) 1) :
    ∃ γ : Set.Ioc (0 : ℝ) 1 → X, Continuous γ ∧
      ∀ (j : ℕ) (t : Set.Ioc (0 : ℝ) 1),
        (2⁻¹ : ℝ) ^ (j + 1) ≤ t.val → t.val ≤ (2⁻¹ : ℝ) ^ j →
          ∃ u : Set.Icc (0 : ℝ) 1, γ t = P j u := by
  let param : ℕ → Set.Ioc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun j t ↦
    Set.projIcc (0 : ℝ) 1 zero_le_one ((2 : ℝ) ^ (j + 1) * t.val - 1)
  have hparam_cont : ∀ j, Continuous (param j) := fun j ↦
    continuous_projIcc.comp ((continuous_const.mul continuous_subtypeVal).sub continuous_const)
  let γ : Set.Ioc (0 : ℝ) 1 → X := fun t ↦ P (dyadicIndex t) (param (dyadicIndex t) t)
  have hγ_eq : ∀ (j : ℕ) (t : Set.Ioc (0 : ℝ) 1),
      (2⁻¹ : ℝ) ^ (j + 1) ≤ t.val → t.val ≤ (2⁻¹ : ℝ) ^ j → γ t = P j (param j t) := by
    intro j t hlo hhi
    rcases lt_or_eq_of_le hlo with hlt | heq
    · have hidx : dyadicIndex t = j := dyadicIndex_eq_of_mem hlt hhi
      simp [γ, hidx]
    · have ht_eq : t = ⟨(2⁻¹ : ℝ) ^ (j + 1), pow_pos (by norm_num) _,
          pow_le_one₀ (by norm_num) (by norm_num)⟩ := Subtype.ext heq.symm
      have hidx : dyadicIndex t = j + 1 := by rw [ht_eq]; exact dyadicIndex_pow_half j
      have hmul1 : (2 : ℝ) ^ (j + 1 + 1) * t.val - 1 = 1 := by
        rw [← heq, pow_succ, inv_pow]
        have hpos : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
        field_simp
        ring
      have hmul0 : (2 : ℝ) ^ (j + 1) * t.val - 1 = 0 := by
        rw [← heq, inv_pow]
        have hpos : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
        field_simp
        ring
      have hp1 : param (j + 1) t = 1 := by ext; simp [param, hmul1]
      have hp0 : param j t = 0 := by ext; simp [param, hmul0]
      simp only [γ, hidx, hp1, hp0, hP_match]
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one t₀.property.1 (by norm_num : (2⁻¹ : ℝ) < 1)
    let U : Set (Set.Ioc (0 : ℝ) 1) := { t | (2⁻¹ : ℝ) ^ (J + 1) < t.val }
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_subtypeVal
    have ht₀_U : t₀ ∈ U := lt_trans
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self J)) hJ
    let F : ℕ → Set (Set.Ioc (0 : ℝ) 1) :=
      fun j ↦ { t | (2⁻¹ : ℝ) ^ (j + 1) ≤ t.val ∧ t.val ≤ (2⁻¹ : ℝ) ^ j }
    have hF_cl : ∀ j, IsClosed (F j) := fun j ↦
      (isClosed_le continuous_const continuous_subtypeVal).inter
        (isClosed_le continuous_subtypeVal continuous_const)
    have hF_cont : ∀ j, ContinuousOn γ (F j) := fun j ↦
      ((hP_cont j).comp (hparam_cont j)).continuousOn.congr fun t ht ↦ hγ_eq j t ht.1 ht.2
    have hU_sub : U ⊆ ⋃ j ∈ Finset.range (J + 1), F j := by
      intro t ht
      obtain ⟨hlo, hhi⟩ := dyadicIndex_spec t
      have hidx_lt : dyadicIndex t < J + 1 := by
        by_contra hge
        push Not at hge
        have hpow : (2⁻¹ : ℝ) ^ (dyadicIndex t) ≤ (2⁻¹ : ℝ) ^ (J + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
        have htU : (2⁻¹ : ℝ) ^ (J + 1) < t.val := ht
        linarith
      exact Set.mem_iUnion₂.mpr ⟨dyadicIndex t, Finset.mem_range.mpr hidx_lt, hlo.le, hhi⟩
    have hcont_union : ContinuousOn γ (⋃ j ∈ Finset.range (J + 1), F j) := by
      have haux : ∀ n : ℕ, ContinuousOn γ (⋃ j ∈ Finset.range n, F j) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.range_add_one, Finset.set_biUnion_insert]
          have hcl_prev : IsClosed (⋃ j ∈ Finset.range n, F j) :=
            (Finset.finite_toSet _).isClosed_biUnion fun j _ ↦ hF_cl j
          exact (hF_cont n).union_of_isClosed ih (hF_cl n) hcl_prev
      exact haux (J + 1)
    exact (hcont_union.mono hU_sub).continuousAt (hU_open.mem_nhds ht₀_U)
  exact ⟨γ, hγ_cont, fun j t hlo hhi ↦ ⟨param j t, hγ_eq j t hlo hhi⟩⟩

/-- **Dyadic curve avoiding compact sets**: in a non-locally-compact completely metrizable
topological group $G \in \mathrm{AR}(\mathfrak{M})$ equipped with a compatible left-invariant
metric $d_L$ inducing `IsTopologicalGroup.leftUniformSpace`, there exists a sequence of positive
real numbers $(\eta_j)_{j \in \mathbb{N}}$ depending only on $(G, d_L)$ such that every compact
subset $E \subseteq G$ admits a continuous curve $\gamma : (0, 1] \to G$ with
$d_L(1, \gamma(t)) < 2^{-(j+1)}$ and $d_L(\gamma(t), e) \ge \eta_j$ for all $e \in E$ and
$t \in [2^{-(j+1)}, 2^{-j}]$. -/
theorem exists_curve_avoiding_isCompact
    (G : Type u) [Group G] [mL : MetricSpace G] [IsTopologicalGroup G]
    [IsCompletelyMetrizableSpace G]
    (hAR : IsAbsoluteRetractForMetrizable G) (hnotLC : ¬ LocallyCompactSpace G)
    (hmL_unif : mL.toUniformSpace = IsTopologicalGroup.leftUniformSpace G)
    (hmL_inv : ∀ x y g : G, dist (g * x) (g * y) = dist x y) :
    ∃ η : ℕ → ℝ, (∀ j, 0 < η j) ∧
      ∀ E : Set G, IsCompact E →
        ∃ γ : Set.Ioc (0 : ℝ) 1 → G, Continuous γ ∧
          ∀ (j : ℕ) (t : Set.Ioc (0 : ℝ) 1),
            (2⁻¹ : ℝ) ^ (j + 1) ≤ t.val → t.val ≤ (2⁻¹ : ℝ) ^ j →
              dist (1 : G) (γ t) < (2⁻¹ : ℝ) ^ (j + 1) ∧
                ∀ e ∈ E, η j ≤ dist (γ t) e := by
  obtain ⟨H, hH0, hH1, hHone⟩ := exists_contraction_of_isAbsoluteRetractForMetrizable hAR (1 : G)
  obtain ⟨scale, hscale_bound, hscale_next_theta⟩ :=
    exists_separated_scale_tower G hnotLC hmL_unif H hHone
  let η : ℕ → ℝ := fun j ↦ min ((scale j).δ / 8) ((scale (j + 1)).δ / 4)
  have hη_pos : ∀ j, 0 < η j := fun j ↦
    lt_min (by linarith [(scale j).hδ]) (by linarith [(scale (j + 1)).hδ])
  refine ⟨η, hη_pos, fun E hE ↦ ?_⟩
  let avoidSet : G → Set G := fun g ↦
    (fun p : Set.Icc (0 : ℝ) 1 × G ↦ (H (p.1, g))⁻¹ * p.2) '' (Set.univ ×ˢ E)
  have havoid_comp : ∀ g : G, IsCompact (avoidSet g) := fun g ↦
    (isCompact_univ.prod hE).image
      (((H.continuous.comp (continuous_fst.prodMk continuous_const)).inv).mul continuous_snd)
  let xStep : (j : ℕ) → { x : G // dist (1 : G) x < (scale j).ρ ∧
      ∀ e ∈ E, (scale j).δ / 4 ≤ dist x e } :=
    Nat.rec
      (let h0 := exists_index_forall_le_dist_of_isCompact (scale 0).hδ (scale 0).hb_sep hE
       ⟨(scale 0).b h0.choose, (scale 0).hb_ball h0.choose, h0.choose_spec⟩)
      (fun j prev ↦
        let hj := exists_index_forall_le_dist_of_isCompact
          (scale (j + 1)).hδ (scale (j + 1)).hb_sep (havoid_comp prev.val)
        ⟨(scale (j + 1)).b hj.choose, (scale (j + 1)).hb_ball hj.choose, fun e he ↦
          hj.choose_spec e ⟨(0, e), ⟨Set.mem_univ _, he⟩, by simp [hH0 prev.val]⟩⟩)
  let x : ℕ → G := fun j ↦ (xStep j).val
  have hx_ball : ∀ j, dist (1 : G) (x j) < (scale j).ρ := fun j ↦ (xStep j).property.1
  have hx_far : ∀ j, ∀ e ∈ E, (scale j).δ / 4 ≤ dist (x j) e := fun j ↦ (xStep j).property.2
  have hx_succ_path_far : ∀ j (s : Set.Icc (0 : ℝ) 1), ∀ e ∈ E,
      (scale (j + 1)).δ / 4 ≤ dist (H (s, x j) * x (j + 1)) e := by
    intro j s e he
    have hspec := (exists_index_forall_le_dist_of_isCompact
      (scale (j + 1)).hδ (scale (j + 1)).hb_sep (havoid_comp (x j))).choose_spec
    have hdist : (scale (j + 1)).δ / 4 ≤ dist (x (j + 1)) ((H (s, x j))⁻¹ * e) :=
      hspec _ ⟨(s, e), ⟨Set.mem_univ _, he⟩, rfl⟩
    have hmul : dist (H (s, x j) * x (j + 1)) e = dist (x (j + 1)) ((H (s, x j))⁻¹ * e) := by
      simpa [mul_assoc] using hmL_inv (x (j + 1)) ((H (s, x j))⁻¹ * e) (H (s, x j))
    rwa [hmul]
  let P : ℕ → Set.Icc (0 : ℝ) 1 → G := fun j ↦ twoSegmentPath H (x j) (x (j + 1))
  have hP_small : ∀ j u, dist (1 : G) (P j u) < (2⁻¹ : ℝ) ^ (j + 1) := by
    intro j u
    have hpow : (2⁻¹ : ℝ) ^ (j + 2) + (2⁻¹ : ℝ) ^ (j + 2) = (2⁻¹ : ℝ) ^ (j + 1) := by
      rw [pow_succ]; ring
    dsimp only [P, twoSegmentPath]
    split_ifs with hu
    · let s : Set.Icc (0 : ℝ) 1 := ⟨2 * u.val, by linarith [u.property.1], by linarith⟩
      have h1 := hscale_bound j (x j) (hx_ball j) s
      have h2 : dist (1 : G) (x (j + 1)) < (2⁻¹ : ℝ) ^ (j + 3) := by
        simpa [hH1, Nat.add_assoc] using hscale_bound (j + 1) (x (j + 1)) (hx_ball (j + 1)) 1
      have h2' : dist (1 : G) (x (j + 1)) < (2⁻¹ : ℝ) ^ (j + 2) :=
        lt_of_lt_of_le h2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))
      have htri := dist_triangle (1 : G) (H (s, x j)) (H (s, x j) * x (j + 1))
      have hshift : dist (H (s, x j)) (H (s, x j) * x (j + 1)) = dist (1 : G) (x (j + 1)) := by
        simpa using hmL_inv (1 : G) (x (j + 1)) (H (s, x j))
      linarith
    · let s : Set.Icc (0 : ℝ) 1 := ⟨2 - 2 * u.val, by linarith [u.property.2], by linarith⟩
      have h1 : dist (1 : G) (x j) < (2⁻¹ : ℝ) ^ (j + 2) := by
        simpa [hH1] using hscale_bound j (x j) (hx_ball j) 1
      have h2 := hscale_bound (j + 1) (x (j + 1)) (hx_ball (j + 1)) s
      have h2' : dist (1 : G) (H (s, x (j + 1))) < (2⁻¹ : ℝ) ^ (j + 2) :=
        lt_of_lt_of_le h2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))
      have htri := dist_triangle (1 : G) (x j) (x j * H (s, x (j + 1)))
      have hshift : dist (x j) (x j * H (s, x (j + 1))) = dist (1 : G) (H (s, x (j + 1))) := by
        simpa using hmL_inv (1 : G) (H (s, x (j + 1))) (x j)
      linarith
  have hP_far : ∀ j u, ∀ e ∈ E, η j ≤ dist (P j u) e := by
    intro j u e he
    dsimp only [P, twoSegmentPath]
    split_ifs with hu
    · exact (min_le_right _ _).trans (hx_succ_path_far j _ e he)
    · let s : Set.Icc (0 : ℝ) 1 := ⟨2 - 2 * u.val, by linarith [u.property.2], by linarith⟩
      have hfar := hx_far j e he
      have hsmall := hscale_next_theta j (x (j + 1)) (hx_ball (j + 1)) s
      have htri := dist_triangle (x j) (x j * H (s, x (j + 1))) e
      have hshift : dist (x j) (x j * H (s, x (j + 1))) = dist (1 : G) (H (s, x (j + 1))) := by
        simpa using hmL_inv (1 : G) (H (s, x (j + 1))) (x j)
      exact (min_le_left _ _).trans (by linarith)
  obtain ⟨γ, hγ_cont, hγ_val⟩ := glue_dyadic_paths P
    (fun j ↦ continuous_twoSegmentPath H hH1 (x j) (x (j + 1)))
    (fun j ↦ by dsimp only [P]; rw [twoSegmentPath_zero H hH0, twoSegmentPath_one H hH0])
  refine ⟨γ, hγ_cont, fun j t hlo hhi ↦ ?_⟩
  obtain ⟨u, hu⟩ := hγ_val j t hlo hhi
  rw [hu]
  exact ⟨hP_small j u, hP_far j u⟩

end DyadicCurve

/-! ### 4. Lipschitz Open-Cover Radius and Dobrowolski–Toruńczyk Discrete Cells -/

section DiscreteCellsTheorem

private lemma exists_lipschitz_cover_radius {X : Type u} [MetricSpace X] [Nonempty X]
    {𝒰 : Set (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : ⋃₀ 𝒰 = Set.univ) :
    ∃ r : X → ℝ, (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1 / 2) ∧
      (∀ x y, |r x - r y| ≤ (1 / 2) * dist x y) ∧
      ∀ x, ∃ U ∈ 𝒰, Metric.ball x (r x) ⊆ U := by
  classical
  let φ : Set X → X → ℝ := fun U x ↦
    if U = Set.univ then 1 else min 1 (Metric.infDist x Uᶜ)
  have hφ_le_one : ∀ U x, φ U x ≤ 1 := fun U x ↦ by
    by_cases hU : U = Set.univ <;> simp [φ, hU]
  have hφ_lip : ∀ U x y, φ U x ≤ φ U y + dist x y := by
    intro U x y
    dsimp only [φ]
    split_ifs with hU
    · linarith [dist_nonneg (x := x) (y := y)]
    · have htri : Metric.infDist x Uᶜ ≤ Metric.infDist y Uᶜ + dist x y :=
        Metric.infDist_le_infDist_add_dist
      rcases min_cases (1 : ℝ) (Metric.infDist y Uᶜ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg)
      · rw [hmin]
        exact (min_le_right _ _).trans htri
  have hφ_pos : ∀ U ∈ 𝒰, ∀ x ∈ U, 0 < φ U x := by
    intro U hU x hx
    dsimp only [φ]
    split_ifs with hUuniv
    · exact zero_lt_one
    · refine lt_min zero_lt_one ?_
      have hne : Uᶜ.Nonempty := by rw [Set.nonempty_compl]; exact hUuniv
      have hcl : IsClosed Uᶜ := (h𝒰_open U hU).isClosed_compl
      rw [← hcl.notMem_iff_infDist_pos hne]
      exact fun hxc ↦ hxc hx
  have hφ_ball : ∀ U ∈ 𝒰, ∀ x y, dist x y < φ U x → y ∈ U := by
    intro U _ x y hlt
    dsimp only [φ] at hlt
    split_ifs at hlt with hUuniv
    · simp [hUuniv]
    · by_contra hy
      have hle : Metric.infDist x Uᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hy
      linarith [lt_of_lt_of_le hlt (min_le_right 1 (Metric.infDist x Uᶜ))]
  have h𝒰_ne : 𝒰.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨U, hU, -⟩ := Set.mem_sUnion.mp (h𝒰_cover ▸ Set.mem_univ x₀)
    exact ⟨U, hU⟩
  let S : X → ℝ := fun x ↦ sSup ((fun U ↦ φ U x) '' 𝒰)
  have hS_bdd : ∀ x, BddAbove ((fun U ↦ φ U x) '' 𝒰) := fun x ↦
    ⟨1, by rintro _ ⟨U, -, rfl⟩; exact hφ_le_one U x⟩
  have hS_pos : ∀ x, 0 < S x := fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰_cover ▸ Set.mem_univ x)
    exact lt_of_lt_of_le (hφ_pos U hU x hxU) (le_csSup (hS_bdd x) ⟨U, hU, rfl⟩)
  have hS_le_one : ∀ x, S x ≤ 1 := fun x ↦
    csSup_le (h𝒰_ne.image _) (by rintro _ ⟨U, -, rfl⟩; exact hφ_le_one U x)
  have hS_lip : ∀ x y, S x ≤ S y + dist x y := fun x y ↦ by
    refine csSup_le (h𝒰_ne.image _) ?_
    rintro _ ⟨U, hU, rfl⟩
    have h1 : φ U y ≤ S y := le_csSup (hS_bdd y) ⟨U, hU, rfl⟩
    linarith [hφ_lip U x y]
  let r : X → ℝ := fun x ↦ S x / 2
  refine ⟨r, fun x ↦ half_pos (hS_pos x), fun x ↦ by dsimp [r]; linarith [hS_le_one x],
    fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [abs_le]
    have h1 := hS_lip x y
    have h2 := hS_lip y x
    rw [dist_comm] at h2
    constructor <;> dsimp [r] <;> linarith
  · have hlt : r x < S x := half_lt_self (hS_pos x)
    obtain ⟨_, ⟨U, hU, rfl⟩, hUgt⟩ := (lt_csSup_iff (hS_bdd x) (h𝒰_ne.image _)).mp hlt
    refine ⟨U, hU, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm] at hy
    exact hφ_ball U hU x y (hy.trans hUgt)

private lemma isDiscreteFamily_range_of_dyadic_sep {X : Type u} [MetricSpace X]
    {r : X → ℝ} (hr_pos : ∀ x, 0 < r x) (hr_le : ∀ x, r x ≤ 1 / 2)
    (hr_lip : ∀ x y, |r x - r y| ≤ (1 / 2) * dist x y)
    {η : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k)
    {f g : ℕ → HilbertCube → X}
    (hg_close : ∀ n z, dist (f n z) (g n z) < r (f n z))
    (hg_sep : ∀ {m n : ℕ}, m < n → ∀ (k : ℕ) (z w : HilbertCube),
      (2⁻¹ : ℝ) ^ (k + 1) ≤ r (f n z) → r (f n z) ≤ (2⁻¹ : ℝ) ^ k →
        η k ≤ dist (g n z) (g m w)) :
    IsDiscreteFamily (fun n ↦ Set.range (g n)) := by
  intro p
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (half_pos (hr_pos p)) (by norm_num : (2⁻¹ : ℝ) < 1)
  let ηMin : ℝ := (Finset.range (J + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩ η
  have hηMin_pos : 0 < ηMin := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hη_pos k
  let ε : ℝ := min (r p / 2) (ηMin / 2)
  have hε_pos : 0 < ε := lt_min (half_pos (hr_pos p)) (half_pos hηMin_pos)
  refine ⟨Metric.ball p ε, Metric.isOpen_ball, Metric.mem_ball_self hε_pos, fun m hm n hn ↦ ?_⟩
  by_contra hne
  wlog hmn : m < n generalizing m n
  · exact this n hn m hm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hmn) (Ne.symm hne))
  obtain ⟨ym, hymV, w, rfl⟩ := hm
  obtain ⟨yn, hynV, z, rfl⟩ := hn
  have hgn_p : dist (g n z) p < ε := by simpa [Metric.mem_ball] using hynV
  have hgm_p : dist (g m w) p < ε := by simpa [Metric.mem_ball] using hymV
  have hrg_gt : 3 / 4 * r p < r (g n z) := by
    have hlip := (abs_le.mp (hr_lip p (g n z))).2
    rw [dist_comm] at hlip
    have hε1 : ε ≤ r p / 2 := min_le_left _ _
    linarith
  have hrf_gt : 2 / 3 * r (g n z) < r (f n z) := by
    have hlip := (abs_le.mp (hr_lip (g n z) (f n z))).2
    rw [dist_comm] at hlip
    have hcl := hg_close n z
    linarith
  have hrf_half : r p / 2 < r (f n z) := by linarith
  let t : Set.Ioc (0 : ℝ) 1 := ⟨r (f n z), hr_pos _, by linarith [hr_le (f n z)]⟩
  obtain ⟨hlo, hhi⟩ := dyadicIndex_spec t
  have hk_lt : dyadicIndex t < J + 1 := by
    by_contra hge
    push Not at hge
    have hpow : (2⁻¹ : ℝ) ^ (dyadicIndex t) ≤ (2⁻¹ : ℝ) ^ (J + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
    have hpow2 : (2⁻¹ : ℝ) ^ (J + 1) < (2⁻¹ : ℝ) ^ J :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self J)
    linarith
  have hη_le : ηMin ≤ η (dyadicIndex t) := Finset.inf'_le η (Finset.mem_range.mpr hk_lt)
  have hsep_dist : η (dyadicIndex t) ≤ dist (g n z) (g m w) :=
    hg_sep hmn (dyadicIndex t) z w hlo.le hhi
  have htri : dist (g n z) (g m w) ≤ dist (g n z) p + dist p (g m w) :=
    dist_triangle (g n z) p (g m w)
  rw [dist_comm p (g m w)] at htri
  have hε2 : ε ≤ ηMin / 2 := min_le_right _ _
  linarith

/-- **Dobrowolski–Toruńczyk discrete-cells theorem**: every non-locally-compact completely
metrizable topological group $G$ (in an arbitrary universe) belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable` satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_of_topologicalGroup
    (G : Type u) [Group G] [tG : TopologicalSpace G] [IsTopologicalGroup G]
    [IsCompletelyMetrizableSpace G]
    (hAR : IsAbsoluteRetractForMetrizable G) (hnotLC : ¬ LocallyCompactSpace G) :
    HasTorunczykDiscreteCellsProperty G := by
  have _ : FirstCountableTopology G := inferInstance
  have _ : T0Space G := inferInstance
  obtain ⟨mL, hmL_unif, hmL_inv⟩ := TopologicalGroup.exists_leftInvariant_metricSpace (G := G)
  have hmL_top : mL.toUniformSpace.toTopologicalSpace = tG := by rw [hmL_unif]; rfl
  let mL' : MetricSpace G := mL.replaceTopology hmL_top.symm
  have hmL'_unif : mL'.toUniformSpace = IsTopologicalGroup.leftUniformSpace G := by
    have heq : mL' = mL := MetricSpace.replaceTopology_eq mL hmL_top.symm
    rw [heq, hmL_unif]
  let _ : MetricSpace G := mL'
  have hmL'_inv : ∀ x y g : G, dist (g * x) (g * y) = dist x y := hmL_inv
  obtain ⟨η, hη_pos, hcurve⟩ :=
    exists_curve_avoiding_isCompact G hAR hnotLC hmL'_unif hmL'_inv
  intro 𝒰 h𝒰_open h𝒰_cover f hf
  obtain ⟨r, hr_pos, hr_le, hr_lip, hr_ball⟩ := exists_lipschitz_cover_radius h𝒰_open h𝒰_cover
  have hr_cont : Continuous r := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨2 * ε, by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    linarith [hr_lip y x]
  have hr_mem_Ioc : ∀ x : G, r x ∈ Set.Ioc (0 : ℝ) 1 := fun x ↦ ⟨hr_pos x, by linarith [hr_le x]⟩
  let step : (n : ℕ) →
      { g : Fin n → HilbertCube → G //
        (∀ i, Continuous (g i)) ∧
        (∀ (i : Fin n) (z : HilbertCube), dist (f i.val z) (g i z) < r (f i.val z)) ∧
        (∀ (i j : Fin n), i < j → ∀ (k : ℕ) (z w : HilbertCube),
          (2⁻¹ : ℝ) ^ (k + 1) ≤ r (f j.val z) → r (f j.val z) ≤ (2⁻¹ : ℝ) ^ k →
            η k ≤ dist (g j z) (g i w)) } :=
    Nat.rec
      ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      fun n prev ↦
        let prevUnion : Set G := ⋃ i : Fin n, Set.range (prev.val i)
        have hprev_comp : IsCompact prevUnion :=
          isCompact_iUnion fun i ↦ isCompact_range (prev.property.1 i)
        let En : Set G := (fun p : G × G ↦ p.1⁻¹ * p.2) '' (Set.range (f n) ×ˢ prevUnion)
        have hEn_comp : IsCompact En :=
          ((isCompact_range (hf n)).prod hprev_comp).image (continuous_fst.inv.mul continuous_snd)
        let hc := hcurve En hEn_comp
        let γ := hc.choose
        let gn : HilbertCube → G := fun z ↦ f n z * γ ⟨r (f n z), hr_mem_Ioc (f n z)⟩
        have hgn_cont : Continuous gn :=
          (hf n).mul (hc.choose_spec.1.comp ((hr_cont.comp (hf n)).subtype_mk _))
        have hgn_close : ∀ z : HilbertCube, dist (f n z) (gn z) < r (f n z) := fun z ↦ by
          let t : Set.Ioc (0 : ℝ) 1 := ⟨r (f n z), hr_mem_Ioc (f n z)⟩
          obtain ⟨hlo, hhi⟩ := dyadicIndex_spec t
          have h1 := (hc.choose_spec.2 (dyadicIndex t) t hlo.le hhi).1
          have hshift : dist (f n z) (gn z) = dist (1 : G) (γ t) := by
            simpa [gn, t] using hmL'_inv (1 : G) (γ t) (f n z)
          rw [hshift]
          exact h1.trans hlo
        have hgn_sep : ∀ (i : Fin n) (k : ℕ) (z w : HilbertCube),
            (2⁻¹ : ℝ) ^ (k + 1) ≤ r (f n z) → r (f n z) ≤ (2⁻¹ : ℝ) ^ k →
              η k ≤ dist (gn z) (prev.val i w) := by
          intro i k z w hlo hhi
          let t : Set.Ioc (0 : ℝ) 1 := ⟨r (f n z), hr_mem_Ioc (f n z)⟩
          have hmem : (f n z)⁻¹ * prev.val i w ∈ En :=
            ⟨(f n z, prev.val i w), ⟨⟨z, rfl⟩, Set.mem_iUnion.mpr ⟨i, ⟨w, rfl⟩⟩⟩, rfl⟩
          have h2 := (hc.choose_spec.2 k t hlo hhi).2 _ hmem
          have hshift : dist (gn z) (prev.val i w) = dist (γ t) ((f n z)⁻¹ * prev.val i w) := by
            simpa [gn, t, mul_assoc] using hmL'_inv (γ t) ((f n z)⁻¹ * prev.val i w) (f n z)
          rwa [hshift]
        ⟨Fin.snoc prev.val gn,
          fun i ↦ Fin.lastCases (by simpa using hgn_cont)
            (fun j ↦ by simpa using prev.property.1 j) i,
          fun i z ↦ Fin.lastCases (by simpa using hgn_close z)
            (fun j ↦ by simpa using prev.property.2.1 j z) i,
          fun i j hij k z w hlo hhi ↦ by
            induction j using Fin.lastCases with
            | last =>
              induction i using Fin.lastCases with
              | last => exact absurd hij (lt_irrefl _)
              | cast i' => simpa using hgn_sep i' k z w hlo hhi
            | cast j' =>
              induction i using Fin.lastCases with
              | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
              | cast i' =>
                simp only [Fin.snoc_castSucc]
                exact prev.property.2.2 i' j' hij k z w hlo hhi⟩
  have hstep_compat : ∀ (n : ℕ) (i : Fin n), (step (n + 1)).val i.castSucc = (step n).val i :=
    fun n i ↦ by simp [step, Fin.snoc_castSucc]
  have hstep_le : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (step n).val ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ = (step m).val i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      exact (hstep_compat k ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩).trans (ih i)
  let g : ℕ → HilbertCube → G := fun n ↦ (step (n + 1)).val (Fin.last n)
  have hg_close : ∀ n z, dist (f n z) (g n z) < r (f n z) := fun n z ↦
    (step (n + 1)).property.2.1 (Fin.last n) z
  have hg_sep : ∀ {m n : ℕ}, m < n → ∀ (k : ℕ) (z w : HilbertCube),
      (2⁻¹ : ℝ) ^ (k + 1) ≤ r (f n z) → r (f n z) ≤ (2⁻¹ : ℝ) ^ k →
        η k ≤ dist (g n z) (g m w) := by
    intro m n hmn k z w hlo hhi
    have hm_eq : (step (n + 1)).val ⟨m, Nat.lt_succ_of_lt hmn⟩ = g m :=
      hstep_le (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hmn)) (Fin.last m)
    rw [← hm_eq]
    exact (step (n + 1)).property.2.2 ⟨m, Nat.lt_succ_of_lt hmn⟩ (Fin.last n) hmn k z w hlo hhi
  refine ⟨g, fun n ↦ (step (n + 1)).property.1 (Fin.last n), fun n z ↦ ?_,
    isDiscreteFamily_range_of_dyadic_sep hr_pos hr_le hr_lip hη_pos hg_close hg_sep⟩
  obtain ⟨U, hU, hball⟩ := hr_ball (f n z)
  refine ⟨U, hU, hball (Metric.mem_ball_self (hr_pos _)), hball ?_⟩
  rw [Metric.mem_ball, dist_comm]
  exact hg_close n z

/-- **Additive Dobrowolski–Toruńczyk discrete-cells theorem**: every non-locally-compact completely
metrizable additive topological group $E$ (in an arbitrary universe) belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable` satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_of_topologicalAddGroup
    (E : Type u) [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [IsCompletelyMetrizableSpace E]
    (hAR : IsAbsoluteRetractForMetrizable E) (hnotLC : ¬ LocallyCompactSpace E) :
    HasTorunczykDiscreteCellsProperty E := by
  let eM : Multiplicative E ≃ₜ E :=
    { toFun := Multiplicative.toAdd
      invFun := Multiplicative.ofAdd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  have _ : IsCompletelyMetrizableSpace (Multiplicative E) :=
    eM.isClosedEmbedding.IsCompletelyMetrizableSpace
  have hnotLC' : ¬ LocallyCompactSpace (Multiplicative E) :=
    fun hlc ↦ hnotLC (eM.locallyCompactSpace_iff.mp hlc)
  exact (hasTorunczykDiscreteCellsProperty_of_topologicalGroup (Multiplicative E)
    (hAR.of_homeomorph eM.symm) hnotLC').of_homeomorph eM

end DiscreteCellsTheorem

end TopologicalSpace
