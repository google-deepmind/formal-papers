module

public import PaperLib.Dynamics.Semigroup.EventualSemiflow
public import PaperLib.Dynamics.Semigroup.LyapunovFunction

import TauCeti.Topology.OmegaLimit

/-!
# Complete Bounded Trajectories, Backward Limit Sets, and Gradient Attractor Structure

Dissipative partial differential equations generate semiflows $S_t : H \to H$ defined only for
nonnegative times $t \ge 0$. On any strictly invariant set $A \subseteq H$ ($S_t(A) = A$ for all
$t \ge 0$), surjectivity of $S_1$ lifts every state $x \in A$ to a complete trajectory
$\gamma : \mathbb{R} \to A$, identifying every global attractor with the bounded kernel section
$\mathcal{K}_b(S)$. When $S$ is a gradient system admitting a global strict Lyapunov functional,
backward and forward limit sets along complete trajectories in a compact global attractor consist
entirely of stationary points, decomposing the attractor into the unstable set of the equilibrium
locus.

## Main declarations

- `Dynamics.Semigroup.IsCompleteTrajectory`, `Dynamics.Semigroup.boundedKernelSection`,
  `Dynamics.Semigroup.alphaLimitSet`, `Dynamics.Semigroup.semiflowUnstableSet`,
  `Dynamics.Semigroup.semiflowPointUnstableSet`.
- `Dynamics.Semigroup.isStrictlyInvariant_iff_forall_exists_isCompleteTrajectory`,
  `Dynamics.Semigroup.IsGlobalAttractor.eq_boundedKernelSection`,
  `Dynamics.Semigroup.IsCompactGlobalAttractor.eq_boundedKernelSection`.
- `Dynamics.Semigroup.mem_alphaLimitSet_iff_exists_seq_tendsto_atBot`,
  `Dynamics.Semigroup.isStrictlyInvariant_alphaLimitSet`,
  `Dynamics.Semigroup.tendsto_infEDist_alphaLimitSet_atBot`,
  `Dynamics.Semigroup.continuous_of_isCompleteTrajectory`,
  `Dynamics.Semigroup.isConnected_alphaLimitSet`.
- `Dynamics.Semigroup.IsGradientSystem.eq_semiflowUnstableSet_stationarySet`,
  `Dynamics.Semigroup.IsGradientSystem.exists_heteroclinic_isCompleteTrajectory`,
  `Dynamics.Semigroup.IsGradientSystem.eq_biUnion_semiflowPointUnstableSet`,
  `Dynamics.Semigroup.semiflowUnstableSet_stationarySet_expContractionFlow`,
  `Dynamics.Semigroup.planarUnitCircle`, `Dynamics.Semigroup.circleRotationSemiflow`.
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Complete trajectories and backward trajectory lifting on sets -/

section CompleteTrajectorySet

open Set

variable {H : Type*}

/-- A curve $\gamma : \mathbb{R} \to H$ is a complete trajectory of $S : \mathbb{R} \to H \to H$ if
$\gamma(s + t) = S_t(\gamma(s))$ for all $s \in \mathbb{R}$ and $t \ge 0$. -/
def IsCompleteTrajectory (S : ℝ → H → H) (γ : ℝ → H) : Prop :=
  ∀ s : ℝ, ∀ ⦃t : ℝ⦄, 0 ≤ t → γ (s + t) = S t (γ s)

lemma isCompleteTrajectory_def :
    IsCompleteTrajectory (H := H) = fun S γ ↦ ∀ s : ℝ, ∀ ⦃t : ℝ⦄, 0 ≤ t → γ (s + t) = S t (γ s) :=
  rfl

@[simp, grind =]
lemma isCompleteTrajectory_iff {S : ℝ → H → H} {γ : ℝ → H} :
    IsCompleteTrajectory S γ ↔ ∀ s : ℝ, ∀ ⦃t : ℝ⦄, 0 ≤ t → γ (s + t) = S t (γ s) := Iff.rfl

lemma IsCompleteTrajectory.map_add_apply {S : ℝ → H → H} {γ : ℝ → H}
    (hγ : IsCompleteTrajectory S γ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) : γ (s + t) = S t (γ s) := hγ s ht

lemma IsCompleteTrajectory.apply_nonneg {S : ℝ → H → H} {γ : ℝ → H}
    (hγ : IsCompleteTrajectory S γ) {t : ℝ} (ht : 0 ≤ t) : γ t = S t (γ 0) := by simpa using hγ 0 ht

lemma IsCompleteTrajectory.apply_sub_eq {S : ℝ → H → H} {γ : ℝ → H}
    (hγ : IsCompleteTrajectory S γ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) : S t (γ (s - t)) = γ s := by
  simpa [sub_add_cancel] using (hγ (s - t) ht).symm

/-- Time-shift invariance of `Dynamics.Semigroup.IsCompleteTrajectory`. -/
lemma IsCompleteTrajectory.shift {S : ℝ → H → H} {γ : ℝ → H}
    (hγ : IsCompleteTrajectory S γ) (u : ℝ) : IsCompleteTrajectory S (fun s ↦ γ (u + s)) :=
  fun s _ ht ↦ by dsimp only; rw [← add_assoc, hγ (u + s) ht]

/-- Every stationary point $z \in H$ of $S$ defines a constant complete trajectory $t \mapsto z$. -/
lemma IsStationaryPoint.isCompleteTrajectory_const {S : ℝ → H → H} {z : H}
    (hz : IsStationaryPoint S z) : IsCompleteTrajectory S (fun _ ↦ z) :=
  fun _ _ ht ↦ (isStationaryPoint_iff.mp hz ht).symm

/-- Non-tautology witness: on any nontrivial carrier $H$ and for any family $S$, there exists a
curve $\gamma : \mathbb{R} \to H$ that is not a complete trajectory of $S$. -/
theorem exists_not_isCompleteTrajectory [Nontrivial H] (S : ℝ → H → H) :
    ∃ γ : ℝ → H, ¬ IsCompleteTrajectory S γ := by
  classical
  rcases exists_pair_ne H with ⟨x, _, -⟩
  rcases exists_ne (S 1 x) with ⟨w, hw⟩
  refine ⟨fun t ↦ if t = 0 then x else w, fun hγ ↦ hw ?_⟩
  simpa using hγ 0 (zero_le_one : (0 : ℝ) ≤ 1)

/-- If every $x \in A$ lies on a complete trajectory $\gamma$ of $S$ in $A$ with $\gamma(0) = x$,
then $A$ is strictly invariant under $S$. -/
lemma isStrictlyInvariant_of_forall_exists_isCompleteTrajectory {S : ℝ → H → H} {A : Set H}
    (h : ∀ x ∈ A, ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ γ 0 = x ∧ range γ ⊆ A) :
    IsStrictlyInvariant S A := by
  rw [isStrictlyInvariant_iff]
  intro t ht
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rcases h x hx with ⟨γ, hγ, rfl, hsub⟩
    exact hγ.apply_nonneg ht ▸ hsub ⟨t, rfl⟩
  · rcases h x hx with ⟨γ, hγ, rfl, hsub⟩
    exact ⟨γ (-t), hsub ⟨-t, rfl⟩, by simpa using (hγ (-t) ht).symm⟩

/-- **Backward trajectory lifting equivalence**: for $S : \mathbb{R} \to H \to H$ satisfying
$S_0(x) = x$ and $S_{t + s}(x) = S_t(S_s(x))$ for $t, s \ge 0$, $A \subseteq H$ is strictly
invariant under $S$ if and only if every $x \in A$ lies on a complete trajectory $\gamma$ of $S$
with $\gamma(0) = x$ and $\gamma(\mathbb{R}) \subseteq A$. -/
theorem isStrictlyInvariant_iff_forall_exists_isCompleteTrajectory {S : ℝ → H → H} {A : Set H}
    (h0 : ∀ x : H, S 0 x = x)
    (hadd : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x)) :
    IsStrictlyInvariant S A ↔
      ∀ x ∈ A, ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ γ 0 = x ∧ range γ ⊆ A := by
  refine ⟨fun hA x hx ↦ ?_, isStrictlyInvariant_of_forall_exists_isCompleteTrajectory⟩
  have h_pre : ∀ y : A, ∃ z : A, S 1 z.val = y.val := fun y ↦ by
    rcases (isStrictlyInvariant_iff.mp hA zero_le_one).symm.subset y.property with ⟨z, hzA, hzy⟩
    exact ⟨⟨z, hzA⟩, hzy⟩
  choose prev hprev using h_pre
  let z : ℕ → A := fun n ↦ prev^[n] ⟨x, hx⟩
  have hz_step : ∀ n : ℕ, S 1 (z (n + 1)).val = (z n).val := fun n ↦ by
    change S 1 (prev^[n + 1] ⟨x, hx⟩).val = (prev^[n] ⟨x, hx⟩).val
    rw [Function.iterate_succ_apply']; exact hprev _
  have hz_iter : ∀ n k : ℕ, S (k : ℝ) (z (n + k)).val = (z n).val := fun n k ↦ by
    induction k with
    | zero => simpa using h0 (z n).val
    | succ k ih =>
      have h_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [h_eq, hadd (Nat.cast_nonneg k) zero_le_one, Nat.add_succ, hz_step (n + k), ih]
  have hz_le : ∀ {n m : ℕ}, n ≤ m → S ((m - n : ℕ) : ℝ) (z m).val = (z n).val := fun {n m} hnm ↦ by
    simpa [Nat.add_sub_of_le hnm] using hz_iter n (m - n)
  let N : ℝ → ℕ := fun s ↦ ⌈max (-s) 0⌉₊
  have hN_nn : ∀ s : ℝ, 0 ≤ s + (N s : ℝ) := fun s ↦ by
    linarith [(le_max_left (-s) 0).trans (Nat.le_ceil (max (-s) 0))]
  let γ : ℝ → H := fun s ↦ S (s + (N s : ℝ)) (z (N s)).val
  have hγ_indep : ∀ (r : ℝ) {m : ℕ}, N r ≤ m → S (r + (m : ℝ)) (z m).val = γ r := fun r {m} hm ↦ by
    have hsplit : r + (m : ℝ) = (r + (N r : ℝ)) + ((m - N r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]; ring
    rw [hsplit, hadd (hN_nn r) (Nat.cast_nonneg _) (z m).val, hz_le hm]
  refine ⟨γ, fun s t ht ↦ ?_, by simp [γ, N, z, h0], ?_⟩
  · let M : ℕ := max (N s) (N (s + t))
    have hsM : 0 ≤ s + (M : ℝ) := by
      linarith [hN_nn s, (Nat.cast_le (α := ℝ)).mpr (le_max_left (N s) (N (s + t)))]
    rw [← hγ_indep (s + t) (le_max_right (N s) (N (s + t))),
      ← hγ_indep s (le_max_left (N s) (N (s + t)))]
    have h_assoc : s + t + (M : ℝ) = t + (s + (M : ℝ)) := by ring
    rw [h_assoc, hadd ht hsM]
  · rintro _ ⟨s, rfl⟩
    have hmem : S (s + (N s : ℝ)) (z (N s)).val ∈ S (s + (N s : ℝ)) '' A :=
      ⟨(z (N s)).val, (z (N s)).property, rfl⟩
    rwa [isStrictlyInvariant_iff.mp hA (hN_nn s)] at hmem

end CompleteTrajectorySet

/-! ### Topological backward limit sets, flow bridges, and pointwise unstable sets -/

section TopologicalAlphaLimit

open Set Filter Topology

variable {H : Type*} [TopologicalSpace H]

/-- Every continuous flow $\phi : \mathrm{Flow}\;\mathbb{R}\;H$ generates complete trajectories. -/
lemma _root_.Flow.isCompleteTrajectory (ϕ : Flow ℝ H) (x : H) :
    IsCompleteTrajectory ϕ (fun t ↦ ϕ t x) :=
  fun s t _ ↦ by dsimp only; rw [add_comm s t, ϕ.map_add t s x]

/-- Backward $\alpha$-limit set $\alpha(\gamma) = \bigcap_{T \in \mathbb{R}}
\overline{\gamma((-\infty, T])}$ of $\gamma : \mathbb{R} \to H$. -/
def alphaLimitSet (γ : ℝ → H) : Set H := ⋂ T : ℝ, closure (γ '' Iic T)

lemma alphaLimitSet_def (γ : ℝ → H) : alphaLimitSet γ = ⋂ T : ℝ, closure (γ '' Iic T) := rfl

lemma mem_alphaLimitSet_iff {γ : ℝ → H} {y : H} :
    y ∈ alphaLimitSet γ ↔ ∀ T : ℝ, y ∈ closure (γ '' Iic T) := mem_iInter

/-- A point $y \in H$ belongs to $\alpha(\gamma)$ if and only if $y$ is a cluster point of
$\gamma(t)$ along `Filter.atBot` ($t \to -\infty$). -/
theorem mem_alphaLimitSet_iff_mapClusterPt {γ : ℝ → H} {y : H} :
    y ∈ alphaLimitSet γ ↔ MapClusterPt y atBot γ := by
  rw [alphaLimitSet_def, mem_iInter, MapClusterPt, clusterPt_iff_forall_mem_closure]
  refine ⟨fun h s hs ↦ ?_, fun h T ↦ h _ (image_mem_map (Iic_mem_atBot T))⟩
  rcases mem_atBot_sets.mp (mem_map.mp hs) with ⟨T, hT⟩
  refine closure_mono ?_ (h T)
  rintro _ ⟨t, ht, rfl⟩; exact hT t ht

/-- Bridge from `alphaLimitSet` to `omegaLimit Filter.atBot` via $(t, s) \mapsto \gamma(s + t)$. -/
theorem alphaLimitSet_eq_omegaLimit_atBot (γ : ℝ → H) :
    alphaLimitSet γ = omegaLimit atBot (fun t s ↦ γ (s + t)) {(0 : ℝ)} := by
  ext y
  rw [mem_alphaLimitSet_iff_mapClusterPt, mem_omegaLimit_singleton_iff_mapClusterPt]
  simp only [zero_add]

/-- Singleton `omegaLimit Filter.atBot` equals `alphaLimitSet` of $t \mapsto \phi_t(x)$. -/
theorem omegaLimit_atBot_singleton_eq_alphaLimitSet {α : Type*} (ϕ : ℝ → α → H) (x : α) :
    omegaLimit atBot ϕ {x} = alphaLimitSet (fun t ↦ ϕ t x) := by
  ext y; rw [mem_omegaLimit_singleton_iff_mapClusterPt, mem_alphaLimitSet_iff_mapClusterPt]

/-- Time-reversal identification of $\alpha(\gamma)$ along `Filter.atTop`. -/
lemma alphaLimitSet_eq_setOf_mapClusterPt_atTop_neg (γ : ℝ → H) :
    alphaLimitSet γ = {y | MapClusterPt y atTop (fun t ↦ γ (-t))} := by
  have hmap : map (Neg.neg : ℝ → ℝ) atTop = atBot := by
    refine le_antisymm tendsto_neg_atTop_atBot ?_
    have h := Filter.map_mono (m := Neg.neg) (tendsto_neg_atBot_atTop (G := ℝ))
    rwa [Filter.map_map, show (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id from funext neg_neg,
      Filter.map_id] at h
  ext y
  rw [mem_alphaLimitSet_iff_mapClusterPt, mem_ofPred_eq, MapClusterPt, MapClusterPt]
  change ClusterPt y (map γ atBot) ↔ ClusterPt y (map (γ ∘ Neg.neg) atTop)
  rw [← Filter.map_map, hmap]

/-- On a $T_1$ space, the backward limit set of a constant curve $t \mapsto c$ is $\{c\}$. -/
@[simp]
lemma alphaLimitSet_const [T1Space H] (c : H) : alphaLimitSet (fun _ : ℝ ↦ c) = {c} := by
  rw [alphaLimitSet_def]
  have h_img : ∀ T : ℝ, closure ((fun _ : ℝ ↦ c) '' Iic T) = ({c} : Set H) := fun T ↦ by
    rw [Nonempty.image_const ⟨T, mem_Iic.mpr le_rfl⟩, closure_singleton]
  simp_rw [h_img, iInter_const]

/-- Time-shift invariance: $\alpha(s \mapsto \gamma(u + s)) = \alpha(\gamma)$. -/
theorem alphaLimitSet_shift (γ : ℝ → H) (u : ℝ) :
    alphaLimitSet (fun s ↦ γ (u + s)) = alphaLimitSet γ := by
  have h_img : ∀ T : ℝ, (fun s ↦ γ (u + s)) '' Iic T = γ '' Iic (u + T) := fun T ↦ by
    ext y; simp only [mem_image, mem_Iic]
    exact ⟨fun ⟨s, hs, hγs⟩ ↦ ⟨u + s, add_le_add_right hs u, hγs⟩,
      fun ⟨r, hr, hγr⟩ ↦ ⟨r - u, by linarith, by simpa [add_sub_cancel] using hγr⟩⟩
  ext y; simp only [alphaLimitSet_def, mem_iInter, h_img]
  exact ⟨fun h R ↦ by simpa [add_sub_cancel] using h (R - u), fun h T ↦ h (u + T)⟩

/-- The backward limit set $\alpha(\gamma)$ is closed in $H$. -/
lemma isClosed_alphaLimitSet (γ : ℝ → H) : IsClosed (alphaLimitSet γ) :=
  alphaLimitSet_def γ ▸ isClosed_iInter fun _ ↦ isClosed_closure

/-- Forward invariance of $\alpha(\gamma)$ along a complete trajectory of a continuous semigroup. -/
lemma isForwardInvariant_alphaLimitSet {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {γ : ℝ → H} (hγ : IsCompleteTrajectory S γ) : IsForwardInvariant S (alphaLimitSet γ) := by
  rw [isForwardInvariant_iff_image_subset]
  rintro t ht _ ⟨y, hy, rfl⟩
  rw [mem_alphaLimitSet_iff] at hy ⊢
  intro T
  refine closure_mono ?_
    (image_closure_subset_closure_image (hS.continuous_map ht) ⟨y, hy (T - t), rfl⟩)
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  exact ⟨s + t, mem_Iic.mpr (by linarith [mem_Iic.mp hs]), hγ s ht⟩

/-- Nonemptiness of $\alpha(\gamma)$ when $\gamma((-\infty, 0])$ lies in a compact set $K$. -/
lemma nonempty_alphaLimitSet {γ : ℝ → H} {K : Set H} (hK : IsCompact K) (hsub : γ '' Iic 0 ⊆ K) :
    (alphaLimitSet γ).Nonempty := by
  have hev : ∀ᶠ t in atBot, γ t ∈ K := by
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with t ht using hsub ⟨t, ht, rfl⟩
  rcases hK.exists_mapClusterPt (tendsto_principal.mpr hev) with ⟨y, -, hy⟩
  exact ⟨y, mem_alphaLimitSet_iff_mapClusterPt.mpr hy⟩

/-- In a Hausdorff space, $\gamma((-\infty, 0]) \subseteq K$ ($K$ compact) implies $\alpha(\gamma)
\subseteq K$. -/
lemma alphaLimitSet_subset [T2Space H] {γ : ℝ → H} {K : Set H} (hK : IsCompact K)
    (hsub : γ '' Iic 0 ⊆ K) : alphaLimitSet γ ⊆ K :=
  (iInter_subset (fun T : ℝ ↦ closure (γ '' Iic T)) 0).trans (closure_minimal hsub hK.isClosed)

/-- Compactness of $\alpha(\gamma)$ in a Hausdorff space when $\gamma((-\infty, 0]) \subseteq K$
($K$ compact). -/
lemma isCompact_alphaLimitSet [T2Space H] {γ : ℝ → H} {K : Set H} (hK : IsCompact K)
    (hsub : γ '' Iic 0 ⊆ K) : IsCompact (alphaLimitSet γ) :=
  hK.of_isClosed_subset (isClosed_alphaLimitSet γ) (alphaLimitSet_subset hK hsub)

/-- If $\gamma$ is a complete trajectory of $S$ with $\gamma(\mathbb{R}) \subseteq K$ and every
forward orbit $t \mapsto S_t(y)$ ($y \in K$) is continuous on $[0, \infty)$, then $\gamma$ is
globally continuous on $\mathbb{R}$. -/
theorem continuous_of_isCompleteTrajectory {S : ℝ → H → H} {γ : ℝ → H} {K : Set H}
    (hγ : IsCompleteTrajectory S γ) (hsub : range γ ⊆ K)
    (hcont : ∀ y ∈ K, ContinuousOn (fun t ↦ S t y) (Ici 0)) : Continuous γ := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let t₀ : ℝ := s₀ - 1
  have h_at1 : ContinuousAt (fun u ↦ S u (γ t₀)) 1 :=
    (hcont (γ t₀) (hsub ⟨t₀, rfl⟩) 1 (mem_Ici.mpr zero_le_one)).continuousAt
      (Ici_mem_nhds zero_lt_one)
  have h_sub_eq : s₀ - t₀ = 1 := by ring
  have h_comp : ContinuousAt (fun s ↦ S (s - t₀) (γ t₀)) s₀ :=
    ContinuousAt.comp (g := fun u ↦ S u (γ t₀)) (h_sub_eq.symm ▸ h_at1)
      (continuous_id.sub continuous_const).continuousAt
  refine h_comp.congr ?_
  filter_upwards [Ioi_mem_nhds (sub_lt_self s₀ zero_lt_one)] with s (hs : t₀ < s)
  rw [← hγ t₀ (sub_pos.mpr hs).le, add_sub_cancel]

/-- In a Hausdorff space $H$, if $\gamma$ is a complete trajectory of $S$ contained in a compact set
$K \subseteq H$ and every forward orbit $t \mapsto S_t(y)$ ($y \in K$) is continuous on
$[0, \infty)$, then $\alpha(\gamma)$ is connected. -/
theorem isConnected_alphaLimitSet [T2Space H] {S : ℝ → H → H} {γ : ℝ → H} {K : Set H}
    (hγ : IsCompleteTrajectory S γ) (hK : IsCompact K) (hsub : range γ ⊆ K)
    (hcont : ∀ y ∈ K, ContinuousOn (fun t ↦ S t y) (Ici 0)) : IsConnected (alphaLimitSet γ) := by
  have hγ_cont : Continuous γ := continuous_of_isCompleteTrajectory hγ hsub hcont
  refine ⟨nonempty_alphaLimitSet hK ((image_subset_range γ _).trans hsub), ?_⟩
  rw [alphaLimitSet_eq_setOf_mapClusterPt_atTop_neg]
  exact TauCeti.isPreconnected_setOf_mapClusterPt_atTop (a := 0) hK
    (hγ_cont.comp continuous_neg).continuousOn (fun t _ ↦ hsub ⟨-t, rfl⟩)

/-- Pointwise semiflow unstable set $W^u_0(z)$ of complete trajectories converging to $z$. -/
def semiflowPointUnstableSet (S : ℝ → H → H) (z : H) : Set H :=
  {x : H | ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ γ 0 = x ∧ Tendsto γ atBot (𝓝 z)}

lemma semiflowPointUnstableSet_def (S : ℝ → H → H) (z : H) :
    semiflowPointUnstableSet S z =
      {x : H | ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ γ 0 = x ∧ Tendsto γ atBot (𝓝 z)} := rfl

@[simp, grind =]
lemma mem_semiflowPointUnstableSet_iff {S : ℝ → H → H} {z x : H} :
    x ∈ semiflowPointUnstableSet S z ↔
      ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ γ 0 = x ∧ Tendsto γ atBot (𝓝 z) := Iff.rfl

/-- Every stationary point $z$ of $S$ belongs to its own pointwise unstable set $W^u_0(z)$. -/
lemma IsStationaryPoint.mem_semiflowPointUnstableSet_self {S : ℝ → H → H} {z : H}
    (hz : IsStationaryPoint S z) : z ∈ semiflowPointUnstableSet S z :=
  ⟨fun _ ↦ z, hz.isCompleteTrajectory_const, rfl, tendsto_const_nhds⟩

/-- For every $z \in H$, the pointwise unstable set $W^u_0(z)$ is strictly invariant under $S$. -/
lemma isStrictlyInvariant_semiflowPointUnstableSet (S : ℝ → H → H) (z : H) :
    IsStrictlyInvariant S (semiflowPointUnstableSet S z) := by
  refine isStrictlyInvariant_of_forall_exists_isCompleteTrajectory fun x hx ↦ ?_
  rcases mem_semiflowPointUnstableSet_iff.mp hx with ⟨γ, hγ, rfl, hlim⟩
  exact ⟨γ, hγ, rfl, fun _ ⟨u, h⟩ ↦ h ▸ ⟨fun s ↦ γ (u + s), hγ.shift u, by simp,
    hlim.comp (tendsto_atBot_add_const_left atBot u tendsto_id)⟩⟩

end TopologicalAlphaLimit

/-! ### Bounded kernel sections, set unstable sets, and global attractor characterization -/

section PseudoMetricKernelAndUnstable

open Set Filter Topology Bornology Metric
open scoped ENNReal

variable {H : Type*} [PseudoMetricSpace H]

/-- Bounded kernel section $\mathcal{K}_b(S)$ of bounded complete trajectories of $S$. -/
def boundedKernelSection (S : ℝ → H → H) : Set H :=
  {x : H | ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ IsBounded (range γ) ∧ γ 0 = x}

lemma boundedKernelSection_def (S : ℝ → H → H) :
    boundedKernelSection S =
      {x : H | ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ IsBounded (range γ) ∧ γ 0 = x} := rfl

@[simp, grind =]
lemma mem_boundedKernelSection_iff {S : ℝ → H → H} {x : H} :
    x ∈ boundedKernelSection S ↔
      ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ IsBounded (range γ) ∧ γ 0 = x := Iff.rfl

/-- Every stationary point of $S$ belongs to $\mathcal{K}_b(S)$. -/
lemma stationarySet_subset_boundedKernelSection (S : ℝ → H → H) :
    stationarySet S ⊆ boundedKernelSection S := fun z hz ↦
  ⟨fun _ ↦ z, (mem_stationarySet_iff.mp hz).isCompleteTrajectory_const,
    isBounded_singleton.subset (fun _ ⟨_, h⟩ ↦ h.symm), rfl⟩

/-- The bounded kernel section $\mathcal{K}_b(S)$ is strictly invariant under $S$. -/
theorem isStrictlyInvariant_boundedKernelSection (S : ℝ → H → H) :
    IsStrictlyInvariant S (boundedKernelSection S) := by
  refine isStrictlyInvariant_of_forall_exists_isCompleteTrajectory fun x hx ↦ ?_
  rcases mem_boundedKernelSection_iff.mp hx with ⟨γ, hγ, hbdd, rfl⟩
  exact ⟨γ, hγ, rfl, fun _ ⟨u, h⟩ ↦ h ▸ ⟨fun s ↦ γ (u + s), hγ.shift u,
    hbdd.subset (fun _ ⟨s, hs⟩ ↦ ⟨u + s, hs⟩), by simp⟩⟩

/-- Every bounded strictly invariant subset $B \subseteq H$ under $S$ satisfying $S_0 = \mathrm{id}$
and $S_{t + s} = S_t \circ S_s$ ($t, s \ge 0$) is contained in $\mathcal{K}_b(S)$. -/
theorem subset_boundedKernelSection_of_isBounded_isStrictlyInvariant {S : ℝ → H → H} {B : Set H}
    (h0 : ∀ x : H, S 0 x = x)
    (hadd : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x))
    (hB_bdd : IsBounded B) (hB_inv : IsStrictlyInvariant S B) :
    B ⊆ boundedKernelSection S := fun x hx ↦ by
  rcases (isStrictlyInvariant_iff_forall_exists_isCompleteTrajectory h0 hadd).mp hB_inv x hx with
    ⟨γ, hγ, rfl, hsub⟩
  exact ⟨γ, hγ, hB_bdd.subset hsub, rfl⟩

/-- If a closed set $M \subseteq H$ uniformly attracts the range of a complete trajectory $\gamma$
of $S$, then $\gamma(\mathbb{R}) \subseteq M$. -/
theorem IsCompleteTrajectory.range_subset_of_uniformlyAttracts {S : ℝ → H → H} {γ : ℝ → H}
    {M : Set H} (hγ : IsCompleteTrajectory S γ) (hM_closed : IsClosed M)
    (h_attr : UniformlyAttracts S M (range γ)) : range γ ⊆ M := by
  rintro _ ⟨s, rfl⟩
  rw [mem_iff_infEDist_zero_of_closed hM_closed]
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto (uniformlyAttracts_iff.mp h_attr) ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact infEDist_le_hausdorffESemidist ⟨γ (s - t), ⟨s - t, rfl⟩, hγ.apply_sub_eq s ht⟩

/-- Every bounded complete trajectory $\gamma$ of $S$ has range contained in any global attractor
$A \subseteq H$ for $S$. -/
theorem IsGlobalAttractor.range_subset_of_isCompleteTrajectory {S : ℝ → H → H} {A : Set H}
    (hA : IsGlobalAttractor S A) {γ : ℝ → H} (hγ : IsCompleteTrajectory S γ)
    (hbdd : IsBounded (range γ)) : range γ ⊆ A :=
  hγ.range_subset_of_uniformlyAttracts hA.isClosed (hA.uniformlyAttracts hbdd)

/-- **Kernel-section characterization of global attractors**: if $S$ satisfies $S_0 = \mathrm{id}$
and $S_{t + s} = S_t \circ S_s$ for $t, s \ge 0$, every global attractor $A \subseteq H$ for $S$
coincides with $\mathcal{K}_b(S)$. -/
theorem IsGlobalAttractor.eq_boundedKernelSection {S : ℝ → H → H} {A : Set H}
    (hA : IsGlobalAttractor S A) (h0 : ∀ x : H, S 0 x = x)
    (hadd : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x)) :
    A = boundedKernelSection S := by
  refine Subset.antisymm
    (subset_boundedKernelSection_of_isBounded_isStrictlyInvariant h0 hadd
      hA.isBounded hA.isStrictlyInvariant) ?_
  rintro x ⟨γ, hγ, hbdd, rfl⟩
  exact IsGlobalAttractor.range_subset_of_isCompleteTrajectory hA hγ hbdd ⟨0, rfl⟩

/-- Semiflow unstable set $W^u(E)$ of complete trajectories approaching $E$ as $t \to -\infty$. -/
def semiflowUnstableSet (S : ℝ → H → H) (E : Set H) : Set H :=
  {x : H | ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ γ 0 = x ∧
    Tendsto (fun t ↦ infEDist (γ t) E) atBot (𝓝 0)}

lemma semiflowUnstableSet_def (S : ℝ → H → H) (E : Set H) :
    semiflowUnstableSet S E =
      {x : H | ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ γ 0 = x ∧
        Tendsto (fun t ↦ infEDist (γ t) E) atBot (𝓝 0)} := rfl

@[simp, grind =]
lemma mem_semiflowUnstableSet_iff {S : ℝ → H → H} {E : Set H} {x : H} :
    x ∈ semiflowUnstableSet S E ↔
      ∃ γ : ℝ → H, IsCompleteTrajectory S γ ∧ γ 0 = x ∧
        Tendsto (fun t ↦ infEDist (γ t) E) atBot (𝓝 0) := Iff.rfl

/-- The semiflow unstable set of the empty set is empty: $W^u(\emptyset) = \emptyset$. -/
@[simp]
lemma semiflowUnstableSet_empty (S : ℝ → H → H) : semiflowUnstableSet S (∅ : Set H) = ∅ := by
  ext x
  simp only [mem_semiflowUnstableSet_iff, infEDist_empty, mem_empty_iff_false, iff_false]
  rintro ⟨_, -, -, hlim⟩
  exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Monotonicity of `Dynamics.Semigroup.semiflowUnstableSet` in the target set. -/
lemma semiflowUnstableSet_mono {S : ℝ → H → H} {E₁ E₂ : Set H} (h : E₁ ⊆ E₂) :
    semiflowUnstableSet S E₁ ⊆ semiflowUnstableSet S E₂ := by
  rintro x ⟨γ, hγ, rfl, hlim⟩
  exact ⟨γ, hγ, rfl, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) (fun _ ↦ infEDist_anti h)⟩

/-- Any stationary subset $E \subseteq \mathcal{E}(S)$ satisfies $E \subseteq W^u(E)$. -/
lemma subset_semiflowUnstableSet_stationarySet {S : ℝ → H → H} {E : Set H}
    (hE : E ⊆ stationarySet S) : E ⊆ semiflowUnstableSet S E := fun z hz ↦
  ⟨fun _ ↦ z, (mem_stationarySet_iff.mp (hE hz)).isCompleteTrajectory_const, rfl,
    by simp [infEDist_zero_of_mem hz]⟩

/-- On a pseudometric space, $W^u(\{z\}) = W^u_0(z)$ for every $z \in H$. -/
@[simp]
lemma semiflowUnstableSet_singleton (S : ℝ → H → H) (z : H) :
    semiflowUnstableSet S {z} = semiflowPointUnstableSet S z := by
  ext x
  simp only [mem_semiflowUnstableSet_iff, mem_semiflowPointUnstableSet_iff, infEDist_singleton,
    EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ (h ε hε).mono fun _ ht ↦ ht.le⟩
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact Eventually.of_forall fun t ↦ edist_lt_top (γ t) z
  · exact (h (ε / 2) (ENNReal.half_pos hε.ne')).mono fun _ ht ↦
      ht.trans_lt (ENNReal.half_lt_self hε.ne' hε_top)

/-- For every $E \subseteq H$, $W^u(E)$ is strictly invariant under $S$. -/
lemma isStrictlyInvariant_semiflowUnstableSet (S : ℝ → H → H) (E : Set H) :
    IsStrictlyInvariant S (semiflowUnstableSet S E) := by
  refine isStrictlyInvariant_of_forall_exists_isCompleteTrajectory fun x hx ↦ ?_
  rcases mem_semiflowUnstableSet_iff.mp hx with ⟨γ, hγ, rfl, hlim⟩
  exact ⟨γ, hγ, rfl, fun _ ⟨u, h⟩ ↦ h ▸ ⟨fun s ↦ γ (u + s), hγ.shift u, by simp,
    hlim.comp (tendsto_atBot_add_const_left atBot u tendsto_id)⟩⟩

/-- Sequential characterization of $\alpha(\gamma)$ via sequences $t_n \to -\infty$. -/
theorem mem_alphaLimitSet_iff_exists_seq_tendsto_atBot {γ : ℝ → H} {y : H} :
    y ∈ alphaLimitSet γ ↔ ∃ t : ℕ → ℝ, Tendsto t atTop atBot ∧ Tendsto (γ ∘ t) atTop (𝓝 y) := by
  constructor
  · intro hy
    have h_ex : ∀ n : ℕ, ∃ τ ≤ -(n : ℝ), dist (γ τ) y < 1 / ((n : ℝ) + 1) := fun n ↦ by
      rcases Metric.mem_closure_iff.mp (mem_alphaLimitSet_iff.mp hy (-(n : ℝ)))
          (1 / ((n : ℝ) + 1)) (by positivity) with ⟨_, ⟨τ, hτ, rfl⟩, hdist⟩
      exact ⟨τ, hτ, dist_comm y (γ τ) ▸ hdist⟩
    choose t ht_le hdist using h_ex
    refine ⟨t, tendsto_atBot_mono ht_le (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn
    exact (hdist n).trans hn
  · rintro ⟨t, ht_bot, hlim⟩
    refine mem_alphaLimitSet_iff.mpr fun T ↦ mem_closure_of_tendsto hlim ?_
    filter_upwards [ht_bot.eventually (eventually_le_atBot T)] with n htn using ⟨t n, htn, rfl⟩

/-- Extended distance approach $\mathrm{dist}^{\mathrm{ext}}(\gamma(t), \alpha(\gamma)) \to 0$ when
$\gamma((-\infty, 0]) \subseteq K$ ($K$ compact). -/
theorem tendsto_infEDist_alphaLimitSet_atBot {γ : ℝ → H} {K : Set H}
    (hK : IsCompact K) (hsub : γ '' Iic 0 ⊆ K) :
    Tendsto (fun t ↦ infEDist (γ t) (alphaLimitSet γ)) atBot (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra h_not
  rw [eventually_atBot] at h_not; push Not at h_not
  choose t ht_le ht_gt using fun n : ℕ ↦ h_not (-(n : ℝ))
  have ht_mem : ∀ n : ℕ, γ (t n) ∈ K := fun n ↦
    hsub ⟨t n, (ht_le n).trans (neg_nonpos.mpr (Nat.cast_nonneg n)), rfl⟩
  rcases hK.isSeqCompact ht_mem with ⟨w, -, φ, hφ_mono, hφ_lim⟩
  have ht_bot : Tendsto (t ∘ φ) atTop atBot :=
    (tendsto_atBot_mono ht_le (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).comp
      hφ_mono.tendsto_atTop
  have hw_alpha : w ∈ alphaLimitSet γ :=
    mem_alphaLimitSet_iff_exists_seq_tendsto_atBot.mpr ⟨t ∘ φ, ht_bot, hφ_lim⟩
  rcases (EMetric.tendsto_nhds.mp hφ_lim ε hε).exists with ⟨k, hk⟩
  exact not_lt_of_ge (infEDist_le_edist_of_mem hw_alpha) (hk.trans (ht_gt (φ k)))

/-- Membership $\gamma(0) \in W^u(\alpha(\gamma))$ when $\gamma((-\infty, 0]) \subseteq K$ ($K$
compact). -/
lemma mem_semiflowUnstableSet_alphaLimitSet {S : ℝ → H → H} {γ : ℝ → H} {K : Set H}
    (hγ : IsCompleteTrajectory S γ) (hK : IsCompact K) (hsub : γ '' Iic 0 ⊆ K) :
    γ 0 ∈ semiflowUnstableSet S (alphaLimitSet γ) :=
  ⟨γ, hγ, rfl, tendsto_infEDist_alphaLimitSet_atBot hK hsub⟩

/-- Restriction of a strict Lyapunov function $\Phi$ from $B \subseteq H$ to $A \subseteq B$. -/
lemma IsStrictLyapunovFunction.mono {S : ℝ → H → H} {A B : Set H} {Φ : H → ℝ}
    (hΦ : IsStrictLyapunovFunction S B Φ) (hAB : A ⊆ B) : IsStrictLyapunovFunction S A Φ :=
  ⟨hΦ.continuousOn.mono hAB, fun _ hx _ ht ↦ hΦ.map_le (hAB hx) ht,
    fun _ hx heq ↦ hΦ.isStationaryPoint_of_forall_eq (hAB hx) heq⟩

/-- Antitonicity of $s \mapsto \Phi(\gamma(s))$ for a strict Lyapunov function $\Phi$ on $K$. -/
theorem antitone_comp_of_isStrictLyapunovFunction {S : ℝ → H → H} {K : Set H} {Φ : H → ℝ}
    (hΦ : IsStrictLyapunovFunction S K Φ) {γ : ℝ → H} (hγ : IsCompleteTrajectory S γ)
    (hsub : range γ ⊆ K) : Antitone (Φ ∘ γ) := fun s₁ s₂ hs ↦ by
  dsimp only [Function.comp_def]
  have h_eq : γ s₂ = S (s₂ - s₁) (γ s₁) := by
    simpa [add_sub_cancel] using hγ s₁ (sub_nonneg.mpr hs)
  exact h_eq ▸ hΦ.map_le (hsub ⟨s₁, rfl⟩) (sub_nonneg.mpr hs)

private lemma tendsto_lyapunov_comp_of_subset {K : Set H} {Φ : H → ℝ}
    (hΦ_cont : ContinuousOn Φ K) {u : ℕ → H} {z : H} (hu : ∀ n, u n ∈ K) (hz : z ∈ K)
    (hlim : Tendsto u atTop (𝓝 z)) : Tendsto (fun n ↦ Φ (u n)) atTop (𝓝 (Φ z)) :=
  (hΦ_cont.continuousWithinAt hz).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hu))

private lemma tendsto_lyapunov_shift_of_tendsto {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {K : Set H} (hK : IsClosed K) {Φ : H → ℝ} (hΦ : IsStrictLyapunovFunction S K Φ)
    {γ : ℝ → H} (hγ : IsCompleteTrajectory S γ) (hsub : range γ ⊆ K)
    {τ : ℕ → ℝ} {z : H} (hlim : Tendsto (fun n ↦ γ (τ n)) atTop (𝓝 z))
    {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n ↦ Φ (γ (τ n + t))) atTop (𝓝 (Φ (S t z))) := by
  have hSt_lim : Tendsto (fun n ↦ γ (τ n + t)) atTop (𝓝 (S t z)) := by
    simp_rw [hγ _ ht]; exact ((hS.continuous_map ht).tendsto z).comp hlim
  have hStz_K : S t z ∈ K :=
    hK.mem_of_tendsto hSt_lim (Eventually.of_forall fun n ↦ hsub ⟨τ n + t, rfl⟩)
  exact tendsto_lyapunov_comp_of_subset hΦ.continuousOn (fun n ↦ hsub ⟨τ n + t, rfl⟩) hStz_K hSt_lim

/-- **Stationarity of backward limit points**: if $K \subseteq H$ is closed, $\Phi : H \to
\mathbb{R}$ is a strict Lyapunov function for a continuous semigroup $S$ on $K$, and $\gamma$ is a
complete trajectory of $S$ in $K$, then $\alpha(\gamma) \subseteq \mathcal{E}(S) \cap K$. -/
theorem alphaLimitSet_subset_stationarySet_of_isStrictLyapunovFunction
    {S : ℝ → H → H} (hS : IsContinuousSemigroup S) {K : Set H} (hK : IsClosed K) {Φ : H → ℝ}
    (hΦ : IsStrictLyapunovFunction S K Φ) {γ : ℝ → H} (hγ : IsCompleteTrajectory S γ)
    (hsub : range γ ⊆ K) : alphaLimitSet γ ⊆ stationarySet S ∩ K := by
  have hαK : alphaLimitSet γ ⊆ K :=
    (iInter_subset (fun T : ℝ ↦ closure (γ '' Iic T)) 0).trans
      (closure_minimal ((image_subset_range γ _).trans hsub) hK)
  have hant : Antitone (Φ ∘ γ) := antitone_comp_of_isStrictLyapunovFunction hΦ hγ hsub
  intro z hz
  refine ⟨mem_stationarySet_iff.mpr (hΦ.isStationaryPoint_of_forall_eq (hαK hz) fun t ht ↦ ?_),
    hαK hz⟩
  refine le_antisymm (hΦ.map_le (hαK hz) ht) ?_
  rcases mem_alphaLimitSet_iff_exists_seq_tendsto_atBot.mp hz with ⟨τ, hτ_bot, hτ_lim⟩
  have hΦ_z := tendsto_lyapunov_comp_of_subset hΦ.continuousOn (fun n ↦ hsub ⟨τ n, rfl⟩) (hαK hz)
    hτ_lim
  have hΦ_Stz := tendsto_lyapunov_shift_of_tendsto hS hK hΦ hγ hsub hτ_lim ht
  have hτt_bot := tendsto_atBot_add_const_right atTop t hτ_bot
  refine le_of_tendsto hΦ_z (Eventually.of_forall fun k ↦ ge_of_tendsto hΦ_Stz ?_)
  filter_upwards [hτt_bot.eventually (eventually_le_atBot (τ k))] with n hn using hant hn

/-- **Stationarity of forward limit points along a complete trajectory**: if $K \subseteq H$ is
closed, $\Phi : H \to \mathbb{R}$ is a strict Lyapunov function for a continuous semigroup $S$ on
$K$, and $\gamma$ is a complete trajectory of $S$ in $K$, then
$\omega^+(\{\gamma(0)\}) \subseteq \mathcal{E}(S) \cap K$. -/
theorem omegaLimit_singleton_subset_stationarySet_inter_of_isStrictLyapunovFunction
    {S : ℝ → H → H} (hS : IsContinuousSemigroup S) {K : Set H} (hK : IsClosed K) {Φ : H → ℝ}
    (hΦ : IsStrictLyapunovFunction S K Φ) {γ : ℝ → H} (hγ : IsCompleteTrajectory S γ)
    (hsub : range γ ⊆ K) : omegaLimit atTop S {γ 0} ⊆ stationarySet S ∩ K := by
  have hωK : omegaLimit atTop S {γ 0} ⊆ K := by
    refine (omegaLimit_subset_closure_tailOrbit S {γ 0} le_rfl).trans (closure_minimal ?_ hK)
    intro y hy
    rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, _, rfl, rfl⟩
    exact hγ.apply_nonneg hτ ▸ hsub ⟨τ, rfl⟩
  have hant : Antitone (Φ ∘ γ) := antitone_comp_of_isStrictLyapunovFunction hΦ hγ hsub
  intro a ha
  refine ⟨mem_stationarySet_iff.mpr (hΦ.isStationaryPoint_of_forall_eq (hωK ha) fun t ht ↦ ?_),
    hωK ha⟩
  refine le_antisymm (hΦ.map_le (hωK ha) ht) ?_
  rcases exists_seq_tendsto_of_mem_omegaLimit_singleton ha with ⟨τ, hτ_nn, hτ_top, h_lim⟩
  have hγ_lim : Tendsto (fun n ↦ γ (τ n)) atTop (𝓝 a) :=
    h_lim.congr fun n ↦ (hγ.apply_nonneg (hτ_nn n)).symm
  have hΦ_a := tendsto_lyapunov_comp_of_subset hΦ.continuousOn (fun n ↦ hsub ⟨τ n, rfl⟩) (hωK ha)
    hγ_lim
  have hΦ_Sta := tendsto_lyapunov_shift_of_tendsto hS hK hΦ hγ hsub hγ_lim ht
  refine ge_of_tendsto hΦ_Sta (Eventually.of_forall fun k ↦ le_of_tendsto hΦ_a ?_)
  filter_upwards [hτ_top.eventually (eventually_ge_atTop (τ k + t))] with n hn using hant hn

/-- For any global attractor $A \subseteq H$ of $S$, $W^u(\mathcal{E}(S)) \subseteq A$. -/
theorem semiflowUnstableSet_stationarySet_subset_of_isGlobalAttractor {S : ℝ → H → H} {A : Set H}
    (hA : IsGlobalAttractor S A) : semiflowUnstableSet S (stationarySet S) ⊆ A := by
  rintro x ⟨γ, hγ, rfl, hlim⟩
  have hev := (ENNReal.tendsto_nhds_zero.mp hlim) (1 / 2) (by norm_num)
  rcases eventually_atBot.mp hev with ⟨T, hT⟩
  let T₀ : ℝ := min T 0
  have hT₀_nonpos : T₀ ≤ 0 := min_le_right T 0
  have h_near : ∀ t ≤ T₀, ∃ z ∈ stationarySet S, dist (γ t) z < 1 := fun t ht ↦ by
    have hlt : infEDist (γ t) (stationarySet S) < 1 :=
      (hT t (ht.trans (min_le_left T 0))).trans_lt (by norm_num)
    rcases infEDist_lt_iff.mp hlt with ⟨z, hz, hdz⟩
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hdz
    exact ⟨z, hz, hdz⟩
  have hE_sub : stationarySet S ⊆ A := stationarySet_subset_of_isGlobalAttractor hA
  rcases Metric.isBounded_iff.mp hA.isBounded with ⟨C, hC⟩
  have hD_bdd : IsBounded (γ '' Iic T₀) := by
    refine Metric.isBounded_iff.mpr ⟨C + 2, ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    rcases h_near t₁ ht₁ with ⟨z₁, hz₁, hd₁⟩
    rcases h_near t₂ ht₂ with ⟨z₂, hz₂, hd₂⟩
    have hd₂' : dist z₂ (γ t₂) < 1 := dist_comm (γ t₂) z₂ ▸ hd₂
    linarith [hC (hE_sub hz₁) (hE_sub hz₂), dist_triangle4 (γ t₁) z₁ z₂ (γ t₂)]
  rw [mem_iff_infEDist_zero_of_closed hA.isClosed]
  refine nonpos_iff_eq_zero.mp
    (ge_of_tendsto (uniformlyAttracts_iff.mp (hA.uniformlyAttracts hD_bdd)) ?_)
  filter_upwards [eventually_ge_atTop (-T₀)] with τ hτ
  have hτ_nn : 0 ≤ τ := (neg_nonneg.mpr hT₀_nonpos).trans hτ
  exact infEDist_le_hausdorffESemidist
    ⟨γ (-τ), ⟨-τ, mem_Iic.mpr (by linarith), rfl⟩, by simpa using (hγ (-τ) hτ_nn).symm⟩

end PseudoMetricKernelAndUnstable

/-! ### Metric-space backward limit invariance and gradient attractor decomposition -/

section MetricGradientAttractor

open Set Filter Topology Bornology Metric

variable {H : Type*} [MetricSpace H]

/-- On a metric space, every compact global attractor $A$ for $S$ ($S_0 = \mathrm{id}$,
$S_{t + s} = S_t \circ S_s$ for $t, s \ge 0$) equals $\mathcal{K}_b(S)$. -/
theorem IsCompactGlobalAttractor.eq_boundedKernelSection {S : ℝ → H → H} {A : Set H}
    (hA : IsCompactGlobalAttractor S A) (h0 : ∀ x : H, S 0 x = x)
    (hadd : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x)) :
    A = boundedKernelSection S :=
  IsGlobalAttractor.eq_boundedKernelSection hA.isGlobalAttractor h0 hadd

/-- Strict invariance of $\alpha(\gamma)$ on a metric space when $\gamma((-\infty, 0]) \subseteq K$
($K$ compact). -/
theorem isStrictlyInvariant_alphaLimitSet {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {γ : ℝ → H} (hγ : IsCompleteTrajectory S γ) {K : Set H} (hK : IsCompact K)
    (hsub : γ '' Iic 0 ⊆ K) : IsStrictlyInvariant S (alphaLimitSet γ) := by
  rw [isStrictlyInvariant_iff]
  intro t ht
  refine Subset.antisymm
    (isForwardInvariant_iff_image_subset.mp (isForwardInvariant_alphaLimitSet hS hγ) ht)
    fun y hy ↦ ?_
  rcases mem_alphaLimitSet_iff_exists_seq_tendsto_atBot.mp hy with ⟨τ, hτ_bot, hτ_lim⟩
  rcases eventually_atTop.mp (hτ_bot.eventually (eventually_le_atBot (0 : ℝ))) with ⟨N, hN⟩
  let s : ℕ → ℝ := fun n ↦ τ (n + N) - t
  have hs_mem : ∀ n : ℕ, γ (s n) ∈ K := fun n ↦
    hsub ⟨s n, mem_Iic.mpr (by linarith [hN (n + N) (Nat.le_add_left N n)]), rfl⟩
  rcases hK.isSeqCompact hs_mem with ⟨z, -, φ, hφ_mono, hφ_lim⟩
  have hs_bot : Tendsto (s ∘ φ) atTop atBot :=
    (tendsto_atBot_add_const_right atTop (-t) (hτ_bot.comp (tendsto_add_atTop_nat N))).comp
      hφ_mono.tendsto_atTop
  have hz_alpha : z ∈ alphaLimitSet γ :=
    mem_alphaLimitSet_iff_exists_seq_tendsto_atBot.mpr ⟨s ∘ φ, hs_bot, hφ_lim⟩
  have hSt_lim : Tendsto (fun k ↦ S t (γ (s (φ k)))) atTop (𝓝 (S t z)) :=
    ((hS.continuous_map ht).tendsto z).comp hφ_lim
  have h_eq : (fun k ↦ S t (γ (s (φ k)))) = fun k ↦ γ (τ (φ k + N)) :=
    funext fun k ↦ by simpa [s, sub_add_cancel] using (hγ (s (φ k)) ht).symm
  have hy_sub : Tendsto (fun k ↦ γ (τ (φ k + N))) atTop (𝓝 y) :=
    hτ_lim.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
  exact ⟨z, hz_alpha, tendsto_nhds_unique (h_eq ▸ hSt_lim) hy_sub⟩

/-- **Gradient attractor decomposition**: for a gradient system with compact global attractor $A$,
$A = W^u(\mathcal{E}(S))$. -/
theorem IsGradientSystem.eq_semiflowUnstableSet_stationarySet {S : ℝ → H → H}
    (hG : IsGradientSystem S) {A : Set H} (hA : IsCompactGlobalAttractor S A) :
    A = semiflowUnstableSet S (stationarySet S) := by
  refine Subset.antisymm ?_ (semiflowUnstableSet_stationarySet_subset_of_isGlobalAttractor
    hA.isGlobalAttractor)
  have hS := hG.isContinuousSemigroup
  rcases hG.exists_isStrictLyapunovFunction with ⟨Φ, hΦ_univ⟩
  have hΦ : IsStrictLyapunovFunction S A Φ := hΦ_univ.mono (subset_univ A)
  intro x hx
  rcases (isStrictlyInvariant_iff_forall_exists_isCompleteTrajectory hS.map_zero
    (fun _ _ ht hs y ↦ hS.map_add ht hs y)).mp hA.isStrictlyInvariant x hx with
    ⟨γ, hγ, rfl, hrange⟩
  exact semiflowUnstableSet_mono
    ((alphaLimitSet_subset_stationarySet_of_isStrictLyapunovFunction
      hS hA.isCompact.isClosed hΦ hγ hrange).trans inter_subset_left)
    (mem_semiflowUnstableSet_alphaLimitSet hγ hA.isCompact ((image_subset_range γ _).trans hrange))

/-- **Heteroclinic orbit structure on gradient attractors with finitely many equilibria**: if
$(S_t, H)$ is a gradient system with compact global attractor $A \subseteq H$, finite stationary set
$\mathcal{E}(S)$, and time-continuous forward orbits on $A$, then every $x \in A$ lies on a
globally continuous complete trajectory $\gamma : \mathbb{R} \to A$ converging to stationary points
$z_- \in \mathcal{E}(S)$ as $t \to -\infty$ and $z_+ \in \mathcal{E}(S)$ as $t \to +\infty$. -/
theorem IsGradientSystem.exists_heteroclinic_isCompleteTrajectory {S : ℝ → H → H}
    (hG : IsGradientSystem S) {A : Set H} (hA : IsCompactGlobalAttractor S A)
    (hfin : (stationarySet S).Finite)
    (hcont : ∀ y ∈ A, ContinuousOn (fun t ↦ S t y) (Ici 0)) {x : H} (hx : x ∈ A) :
    ∃ z_minus ∈ stationarySet S, ∃ z_plus ∈ stationarySet S, ∃ γ : ℝ → H,
      Continuous γ ∧ IsCompleteTrajectory S γ ∧ range γ ⊆ A ∧ γ 0 = x ∧
        Tendsto γ atBot (𝓝 z_minus) ∧ Tendsto γ atTop (𝓝 z_plus) := by
  have hS := hG.isContinuousSemigroup
  rcases hG.exists_isStrictLyapunovFunction with ⟨Φ, hΦ_univ⟩
  have hΦ : IsStrictLyapunovFunction S A Φ := hΦ_univ.mono (subset_univ A)
  rcases (isStrictlyInvariant_iff_forall_exists_isCompleteTrajectory hS.map_zero
    (fun _ _ ht hs y ↦ hS.map_add ht hs y)).mp hA.isStrictlyInvariant x hx with
    ⟨γ, hγ, rfl, hrange⟩
  have hγ_cont : Continuous γ := continuous_of_isCompleteTrajectory hγ hrange hcont
  have hsub_minus : {y | MapClusterPt y atTop (fun t ↦ γ (-t))} ⊆ stationarySet S := by
    rw [← alphaLimitSet_eq_setOf_mapClusterPt_atTop_neg]
    exact (alphaLimitSet_subset_stationarySet_of_isStrictLyapunovFunction
      hS hA.isCompact.isClosed hΦ hγ hrange).trans inter_subset_left
  rcases TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset (a := 0) hA.isCompact
      (hγ_cont.comp continuous_neg).continuousOn (fun t _ ↦ hrange ⟨-t, rfl⟩) hfin hsub_minus with
    ⟨z_minus, hz_minus, hlim_neg⟩
  have hlim_minus : Tendsto γ atBot (𝓝 z_minus) := by
    simpa [Function.comp_def] using hlim_neg.comp tendsto_neg_atBot_atTop
  have hsub_plus : {y | MapClusterPt y atTop γ} ⊆ stationarySet S := by
    have hev : γ =ᶠ[atTop] fun t ↦ S t (γ 0) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hγ.apply_nonneg ht
    intro y hy
    have hy_ω : y ∈ omegaLimit atTop S {γ 0} := by
      rw [mem_omegaLimit_singleton_iff_mapClusterPt]
      rwa [MapClusterPt, ← Filter.map_congr hev]
    exact ((omegaLimit_singleton_subset_stationarySet_inter_of_isStrictLyapunovFunction
      hS hA.isCompact.isClosed hΦ hγ hrange) hy_ω).1
  rcases TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset (a := 0) hA.isCompact
      hγ_cont.continuousOn (fun t _ ↦ hrange ⟨t, rfl⟩) hfin hsub_plus with
    ⟨z_plus, hz_plus, hlim_plus⟩
  exact ⟨z_minus, hz_minus, z_plus, hz_plus, γ, hγ_cont, hγ, hrange, rfl, hlim_minus, hlim_plus⟩

/-- **Pointwise unstable-set decomposition**: for a gradient system with compact global attractor
$A$, finite $\mathcal{E}(S)$, and time-continuous forward orbits on $A$,
$A = \bigcup_{z \in \mathcal{E}(S)} W^u_0(z)$. -/
theorem IsGradientSystem.eq_biUnion_semiflowPointUnstableSet {S : ℝ → H → H}
    (hG : IsGradientSystem S) {A : Set H} (hA : IsCompactGlobalAttractor S A)
    (hfin : (stationarySet S).Finite)
    (hcont : ∀ y ∈ A, ContinuousOn (fun t ↦ S t y) (Ici 0)) :
    A = ⋃ z ∈ stationarySet S, semiflowPointUnstableSet S z := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · rcases hG.exists_heteroclinic_isCompleteTrajectory hA hfin hcont hx with
      ⟨z_minus, hz_minus, -, -, γ, -, hγ, -, hγ0, hlim_minus, -⟩
    exact mem_biUnion hz_minus ⟨γ, hγ, hγ0, hlim_minus⟩
  · rw [iUnion₂_subset_iff, hG.eq_semiflowUnstableSet_stationarySet hA]
    intro z hz
    rw [← semiflowUnstableSet_singleton]
    exact semiflowUnstableSet_mono (singleton_subset_iff.mpr hz)

end MetricGradientAttractor

/-! ### Concrete gradient and non-gradient separation witnesses -/

section ExpContractionTrajectoryWitnesses

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every orbit $t \mapsto e^{-\gamma t} x$ is a complete trajectory of `expContractionFlow`. -/
lemma isCompleteTrajectory_expContractionFlow (γ : ℝ) (x : E) :
    IsCompleteTrajectory (expContractionFlow γ) (fun t ↦ expContractionFlow γ t x) :=
  fun s t _ ↦ by dsimp only; rw [add_comm s t, expContractionFlow_add]

/-- On any nontrivial real normed space $E$ ($\gamma \ne 0$), `expContractionFlow` admits a
nonconstant complete trajectory. -/
theorem exists_nonconst_isCompleteTrajectory_expContractionFlow [Nontrivial E] {γ : ℝ}
    (hγ : γ ≠ 0) : ∃ u : ℝ → E, IsCompleteTrajectory (expContractionFlow γ) u ∧ u 0 ≠ u 1 := by
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  refine ⟨fun t ↦ expContractionFlow γ t v, isCompleteTrajectory_expContractionFlow γ v, ?_⟩
  dsimp only
  rw [expContractionFlow_zero, expContractionFlow_apply, mul_one]
  intro heq
  have hsub : (Real.exp (-γ) - 1) • v = 0 := by rw [sub_smul, one_smul, ← heq, sub_self]
  rcases smul_eq_zero.mp hsub with hexp | hv0
  · exact hγ (neg_eq_zero.mp ((Real.exp_eq_one_iff (-γ)).mp (sub_eq_zero.mp hexp)))
  · exact hv hv0

/-- For $\gamma > 0$, $\mathcal{K}_b(S_\gamma) = \{0\}$ on any real normed space $E$. -/
theorem boundedKernelSection_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    boundedKernelSection (expContractionFlow (E := E) γ) = {0} :=
  (IsGlobalAttractor.eq_boundedKernelSection
    (isGlobalAttractor_singleton_zero_expContractionFlow hγ)
    (expContractionFlow_zero γ) (fun t s _ _ x ↦ expContractionFlow_add γ t s x)).symm

/-- Positive gradient witness: for $\gamma > 0$, $W^u(\mathcal{E}(S_\gamma)) = \{0\}$ on $E$. -/
theorem semiflowUnstableSet_stationarySet_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    semiflowUnstableSet (expContractionFlow γ) (stationarySet (expContractionFlow (E := E) γ)) =
      {(0 : E)} :=
  ((isGradientSystem_expContractionFlow hγ).eq_semiflowUnstableSet_stationarySet
    (isCompactGlobalAttractor_singleton_zero_expContractionFlow hγ)).symm

/-- For $\gamma > 0$, $W^u_0(0) = \{0\}$ under
`PaperLib.Dynamics.Semigroup.expContractionFlow` on $E$. -/
theorem semiflowPointUnstableSet_zero_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    semiflowPointUnstableSet (expContractionFlow γ) (0 : E) = {(0 : E)} := by
  calc
    semiflowPointUnstableSet (expContractionFlow γ) (0 : E) =
        semiflowUnstableSet (expContractionFlow γ) {(0 : E)} :=
      (semiflowUnstableSet_singleton _ _).symm
    _ = semiflowUnstableSet (expContractionFlow γ)
          (stationarySet (expContractionFlow (E := E) γ)) := by
      rw [stationarySet_expContractionFlow hγ.ne']
    _ = {(0 : E)} := semiflowUnstableSet_stationarySet_expContractionFlow hγ

/-- On any nontrivial real normed space $E$, some $v \ne 0$ lies outside $\mathcal{K}_b(S_1)$ and
$W^u(\mathcal{E}(S_1))$. -/
theorem exists_not_mem_semiflowUnstableSet_expContractionFlow [Nontrivial E] :
    ∃ v : E, v ≠ 0 ∧ v ∉ boundedKernelSection (expContractionFlow (E := E) 1) ∧
      v ∉ semiflowUnstableSet (expContractionFlow 1)
        (stationarySet (expContractionFlow (E := E) 1)) := by
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  exact ⟨v, hv, by simpa [boundedKernelSection_expContractionFlow zero_lt_one] using hv,
    by simpa [semiflowUnstableSet_stationarySet_expContractionFlow zero_lt_one] using hv⟩

end ExpContractionTrajectoryWitnesses

section UnitCircleRotationWitness

open Set Filter Topology Bornology Metric

/-- The unit circle $S^1 = \{p \in \mathbb{R} \times \mathbb{R} \mid p_1^2 + p_2^2 = 1\}$. -/
def planarUnitCircle : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}

lemma planarUnitCircle_def : planarUnitCircle = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := rfl

@[simp, grind =]
lemma mem_planarUnitCircle_iff {p : ℝ × ℝ} : p ∈ planarUnitCircle ↔ p.1 ^ 2 + p.2 ^ 2 = 1 :=
  Iff.rfl

/-- `Dynamics.Semigroup.planarUnitCircle` is closed in $\mathbb{R} \times \mathbb{R}$. -/
lemma isClosed_planarUnitCircle : IsClosed planarUnitCircle :=
  planarUnitCircle_def ▸ isClosed_eq (by fun_prop) continuous_const

/-- `Dynamics.Semigroup.planarUnitCircle` is bounded in $\mathbb{R} \times \mathbb{R}$. -/
lemma isBounded_planarUnitCircle : IsBounded planarUnitCircle := by
  refine (isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun p hp ↦ ?_
  rw [mem_planarUnitCircle_iff] at hp
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs]
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg p.2, sq_nonneg (p.1 + 1)],
      by nlinarith [sq_nonneg p.2, sq_nonneg (p.1 - 1)]⟩
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg p.1, sq_nonneg (p.2 + 1)],
      by nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1)]⟩

/-- `Dynamics.Semigroup.planarUnitCircle` is compact in $\mathbb{R} \times \mathbb{R}$. -/
lemma isCompact_planarUnitCircle : IsCompact planarUnitCircle :=
  Metric.isCompact_of_isClosed_isBounded isClosed_planarUnitCircle isBounded_planarUnitCircle

/-- For every angle $t \in \mathbb{R}$, `Dynamics.Semigroup.planarRotationFlow` preserves $S^1$. -/
lemma planarRotationFlow_mem_planarUnitCircle (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ planarUnitCircle) :
    planarRotationFlow t p ∈ planarUnitCircle := by
  rw [mem_planarUnitCircle_iff] at hp ⊢
  rw [planarRotationFlow_fst, planarRotationFlow_snd]
  calc
    (p.1 * Real.cos t - p.2 * Real.sin t) ^ 2 + (p.1 * Real.sin t + p.2 * Real.cos t) ^ 2 =
        (p.1 ^ 2 + p.2 ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    _ = 1 * 1 := by rw [hp, Real.sin_sq_add_cos_sq]
    _ = 1 := mul_one 1

/-- `planarUnitCircle` is forward invariant under `planarRotationFlow`. -/
lemma isForwardInvariant_planarUnitCircle :
    IsForwardInvariant planarRotationFlow planarUnitCircle :=
  fun t _ _ hp ↦ planarRotationFlow_mem_planarUnitCircle t hp

/-- Compact-space instance on the subtype `Dynamics.Semigroup.planarUnitCircle`. -/
instance instCompactSpacePlanarUnitCircle : CompactSpace planarUnitCircle :=
  isCompact_iff_compactSpace.mp isCompact_planarUnitCircle

/-- Nontriviality instance on `Dynamics.Semigroup.planarUnitCircle` ($(1, 0) \ne (-1, 0)$). -/
instance instNontrivialPlanarUnitCircle : Nontrivial planarUnitCircle :=
  ⟨⟨(1, 0), by simp⟩, ⟨(-1, 0), by simp⟩, fun h ↦ by
    linarith [congr_arg (fun z : planarUnitCircle ↦ z.val.1) h]⟩

/-- The planar rotation semiflow restricted to the invariant unit circle subtype $S^1$. -/
noncomputable def circleRotationSemiflow : ℝ → planarUnitCircle → planarUnitCircle :=
  restrictSemigroup planarRotationFlow planarUnitCircle isForwardInvariant_planarUnitCircle

lemma circleRotationSemiflow_def :
    circleRotationSemiflow =
      restrictSemigroup planarRotationFlow planarUnitCircle isForwardInvariant_planarUnitCircle :=
  rfl

@[simp, grind =]
lemma coe_circleRotationSemiflow_of_nonneg {t : ℝ} (ht : 0 ≤ t) (z : planarUnitCircle) :
    (circleRotationSemiflow t z : ℝ × ℝ) = planarRotationFlow t z.val := by
  rw [circleRotationSemiflow_def, coe_restrictSemigroup_of_nonneg _ _ _ ht]

@[simp, grind =]
lemma circleRotationSemiflow_of_neg {t : ℝ} (ht : t < 0) (z : planarUnitCircle) :
    circleRotationSemiflow t z = z := by
  rw [circleRotationSemiflow_def, restrictSemigroup_of_neg _ _ _ ht]

/-- `Dynamics.Semigroup.circleRotationSemiflow` is a continuous dynamical semigroup on $S^1$. -/
theorem isContinuousSemigroup_circleRotationSemiflow :
    IsContinuousSemigroup circleRotationSemiflow :=
  circleRotationSemiflow_def ▸ isContinuousSemigroup_restrictSemigroup
    (IsContinuousSemigroup.isSemiflowOn isContinuousSemigroup_planarRotationFlow
      planarUnitCircle)
    isForwardInvariant_planarUnitCircle

/-- `Set.univ` is a compact global attractor for `circleRotationSemiflow` on $S^1$. -/
theorem isCompactGlobalAttractor_univ_circleRotationSemiflow :
    IsCompactGlobalAttractor circleRotationSemiflow (univ : Set planarUnitCircle) := by
  rw [isCompactGlobalAttractor_iff]
  refine ⟨isCompact_univ, isStrictlyInvariant_iff.mpr fun t ht ↦ ?_, fun D _ ↦ ?_⟩
  · refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
    refine ⟨⟨planarRotationFlow (-t) z.val, planarRotationFlow_mem_planarUnitCircle
        (-t) z.property⟩,
      mem_univ _, Subtype.ext ?_⟩
    rw [coe_circleRotationSemiflow_of_nonneg ht, ← planarRotationFlow_add, add_neg_cancel,
      planarRotationFlow_zero]
  · rw [uniformlyAttracts_iff]
    have hzero : (fun t : ℝ ↦ hausdorffESemidist (circleRotationSemiflow t '' D) univ) =
        fun _ ↦ 0 :=
      funext fun _ ↦ isClosed_univ.hausdorffESemidist_eq_zero_iff.mpr (subset_univ _)
    exact hzero ▸ tendsto_const_nhds

/-- `circleRotationSemiflow` has empty stationary set on $S^1$. -/
theorem stationarySet_circleRotationSemiflow : stationarySet circleRotationSemiflow = ∅ := by
  ext z
  simp only [mem_stationarySet_iff, isStationaryPoint_iff, mem_empty_iff_false, iff_false]
  intro hz
  have hpi : (circleRotationSemiflow Real.pi z : ℝ × ℝ) = z.val :=
    congr_arg Subtype.val (hz Real.pi_pos.le)
  rw [coe_circleRotationSemiflow_of_nonneg Real.pi_pos.le] at hpi
  have h1 : (planarRotationFlow Real.pi z.val).1 = z.val.1 := congr_arg Prod.fst hpi
  have h2 : (planarRotationFlow Real.pi z.val).2 = z.val.2 := congr_arg Prod.snd hpi
  simp only [planarRotationFlow_fst, planarRotationFlow_snd, Real.cos_pi, Real.sin_pi, mul_neg,
    mul_one, mul_zero, sub_zero, zero_add] at h1 h2
  have hz_mem : z.val.1 ^ 2 + z.val.2 ^ 2 = 1 := mem_planarUnitCircle_iff.mp z.property
  nlinarith

/-- For the restricted planar rotation semiflow on $S^1$, $W^u(\mathcal{E}_{S^1}) = \emptyset$. -/
theorem semiflowUnstableSet_stationarySet_circleRotationSemiflow :
    semiflowUnstableSet circleRotationSemiflow (stationarySet circleRotationSemiflow) = ∅ := by
  rw [stationarySet_circleRotationSemiflow, semiflowUnstableSet_empty]

/-- Non-gradient separation witness on $S^1$: $W^u(\mathcal{E}_{S^1}) = \emptyset \ne S^1$. -/
theorem semiflowUnstableSet_stationarySet_circleRotationSemiflow_ne_univ :
    semiflowUnstableSet circleRotationSemiflow (stationarySet circleRotationSemiflow) ≠
      (univ : Set planarUnitCircle) := by
  rw [semiflowUnstableSet_stationarySet_circleRotationSemiflow]
  intro h_eq
  exact notMem_empty (⟨(1, 0), by simp⟩ : planarUnitCircle) (h_eq ▸ mem_univ _)

/-- `circleRotationSemiflow` on $S^1$ is not a gradient system. -/
theorem not_isGradientSystem_circleRotationSemiflow :
    ¬ IsGradientSystem circleRotationSemiflow := fun hG ↦
  semiflowUnstableSet_stationarySet_circleRotationSemiflow_ne_univ
    (hG.eq_semiflowUnstableSet_stationarySet
      isCompactGlobalAttractor_univ_circleRotationSemiflow).symm

end UnitCircleRotationWitness

end Dynamics.Semigroup
