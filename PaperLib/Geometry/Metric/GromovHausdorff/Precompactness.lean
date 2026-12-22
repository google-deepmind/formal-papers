module

public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence

import Mathlib.Topology.MetricSpace.Completion
import TauCeti.Topology.EMetricSpace.Ascoli
import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# Pointed Gromov–Hausdorff Uniqueness and Gromov's Precompactness Theorem

This module proves the surjectivity of isometric self-maps on compact sets, pointed isometry
uniqueness of proper pointed Gromov–Hausdorff limits, and Gromov's pointed precompactness theorem:

- Surjectivity of isometric self-maps on compact subsets
  (`IsCompact.image_eq_self_of_isometry_mapsTo`).
- Pointed isometry uniqueness of proper pointed Gromov–Hausdorff limits
  (`GromovHausdorff.exists_isometryEquiv_of_tendstoPointedGH`), proved via Arzelà–Ascoli extraction
  and compact self-isometry surjectivity.
- Gromov's pointed precompactness theorem from uniform ball-covering bounds
  (`GromovHausdorff.exists_subseq_tendstoPointedGH_of_cover`), proved via Cantor diagonalization
  and metric completion.

## Main declarations

- `IsCompact.image_eq_self_of_isometry_mapsTo`: surjectivity of isometric self-maps of compact
  subsets.
- `GromovHausdorff.exists_isometryEquiv_of_tendstoPointedGH`: pointed isometry uniqueness of
  proper pointed Gromov–Hausdorff limits.
- `GromovHausdorff.exists_subseq_tendstoPointedGH_of_cover`: Gromov's pointed precompactness
  theorem.
-/

public section

open Filter Metric Set
open scoped Topology

/-! ### Surjectivity of Self-Isometries on Compact Sets and Pointed Uniqueness -/

/-- Every isometric self-map of a compact subset of a metric space is surjective onto that
compact subset. -/
theorem IsCompact.image_eq_self_of_isometry_mapsTo {Y : Type*} [MetricSpace Y]
    {K : Set Y} (hK : IsCompact K) {T : Y → Y} (hT : Isometry T) (hmaps : MapsTo T K K) :
    T '' K = K := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hTK : Isometry (hmaps.restrict T K K) := fun x y ↦ hT x.val y.val
  refine hmaps.image_subset.antisymm fun w hw ↦ ?_
  obtain ⟨⟨z, hz⟩, hzw⟩ := hTK.surjective_of_compactSpace ⟨w, hw⟩
  exact ⟨z, hz, congrArg Subtype.val hzw⟩

namespace GromovHausdorff

section Uniqueness

private lemma edist_nhds_liminf_le {Z : Type*} [PseudoEMetricSpace Z]
    ⦃v w : ℕ → Z⦄ ⦃y z : Z⦄ (hv : Tendsto v atTop (𝓝 y)) (hw : Tendsto w atTop (𝓝 z)) :
    edist y z ≤ liminf (fun n ↦ edist (v n) (w n)) atTop := by
  rw [(hv.edist hw).liminf_eq]

private lemma exists_pointed_isometry_of_tendstoPointedGH.{u}
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {p : ∀ n, X n}
    {Y₁ : Type*} [MetricSpace Y₁] [ProperSpace Y₁] {q₁ : Y₁}
    {Y₂ : Type*} [MetricSpace Y₂] [ProperSpace Y₂] {q₂ : Y₂}
    (h₁ : TendstoPointedGH X p q₁) (h₂ : TendstoPointedGH X p q₂) :
    ∃ F : Y₁ → Y₂, Isometry F ∧ F q₁ = q₂ := by
  classical
  let r_k : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hr_pos : ∀ k, 0 < r_k k := fun k ↦ by dsimp only [r_k]; positivity
  have hr_le : ∀ k, r_k k ≤ 1 := fun k ↦ pow_le_one₀ (by positivity) (by norm_num)
  have hr_zero : Tendsto r_k atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  choose nk hfk hgk using fun k : ℕ ↦
    ((tendstoPointedGH_iff.1 h₁ (k + 1) (by positivity) (r_k k) (hr_pos k)).and
      (tendstoPointedGH_iff.1 h₂ (k + 1) (by positivity) (r_k k) (hr_pos k))).exists
  choose fk hfk_spec using hfk
  choose gk hgk_spec using hgk
  have hfk_u := fun k ↦ isPointedGHApprox_iff.1 (hfk_spec k)
  have hgk_u := fun k ↦ isPointedGHApprox_iff.1 (hgk_spec k)
  have hz_ex : ∀ (k : ℕ) (y : Y₁), dist y q₁ ≤ (k + 1 : ℝ) - r_k k →
      ∃ x ∈ closedBall (p (nk k)) (k + 1 : ℝ), dist (fk k x) y < r_k k :=
    fun k y hy ↦ (hfk_u k).2.2 y hy
  let zk : ∀ k : ℕ, Y₁ → X (nk k) := fun k y ↦
    if hy : y ≠ q₁ ∧ dist y q₁ ≤ (k + 1 : ℝ) - r_k k then (hz_ex k y hy.2).choose else p (nk k)
  let hk : ℕ → Y₁ → Y₂ := fun k y ↦ gk k (zk k y)
  have hzk_q₁ : ∀ k, zk k q₁ = p (nk k) := fun k ↦ by simp [zk]
  have hhk_q₁ : ∀ k, hk k q₁ = q₂ := fun k ↦ by simp only [hk, hzk_q₁, (hgk_u k).1]
  have hzk_mem : ∀ (k : ℕ) (y : Y₁),
      zk k y ∈ closedBall (p (nk k)) (min (k + 1 : ℝ) (dist y q₁ + 2)) := by
    intro k y
    by_cases hy : y ≠ q₁ ∧ dist y q₁ ≤ (k + 1 : ℝ) - r_k k
    · have hspec := (hz_ex k y hy.2).choose_spec
      rw [show zk k y = (hz_ex k y hy.2).choose from dite_eq_left hy, mem_closedBall, le_min_iff]
      refine ⟨mem_closedBall.1 hspec.1, ?_⟩
      have hf_d := (hfk_u k).2.1 _ hspec.1 (p (nk k)) (mem_closedBall_self (by positivity))
      rw [(hfk_u k).1] at hf_d
      linarith [(abs_lt.1 hf_d).1, hspec.2, hr_le k,
        dist_triangle (fk k (hz_ex k y hy.2).choose) y q₁]
    · rw [show zk k y = p (nk k) from dite_eq_right hy, mem_closedBall, dist_self, le_min_iff]
      exact ⟨by positivity, by positivity⟩
  have hhk_mem : ∀ k y, hk k y ∈ closedBall q₂ (dist y q₁ + 3) := by
    intro k y
    have hball := closedBall_subset_closedBall (min_le_left _ _) (hzk_mem k y)
    have hdist := mem_closedBall.1 (closedBall_subset_closedBall (min_le_right _ _) (hzk_mem k y))
    have hg_d := (hgk_u k).2.1 (zk k y) hball (p (nk k)) (mem_closedBall_self (by positivity))
    rw [(hgk_u k).1] at hg_d
    exact mem_closedBall.2 (by linarith [(abs_lt.1 hg_d).2, hr_le k])
  have hzk_approx : ∀ y : Y₁, ∀ᶠ k : ℕ in atTop,
      zk k y ∈ closedBall (p (nk k)) (k + 1 : ℝ) ∧ dist (fk k (zk k y)) y < r_k k := by
    intro y
    obtain ⟨K, hK⟩ := exists_nat_gt (dist y q₁)
    filter_upwards [eventually_ge_atTop K] with k hk_ge
    have hy_le : dist y q₁ ≤ (k + 1 : ℝ) - r_k k := by
      linarith [show (K : ℝ) ≤ k from Nat.cast_le.2 hk_ge, hr_le k]
    by_cases hyq : y = q₁
    · subst hyq
      exact ⟨by simp only [hzk_q₁, mem_closedBall, dist_self]; positivity,
        by simpa [hzk_q₁, (hfk_u k).1] using hr_pos k⟩
    · rw [show zk k y = (hz_ex k y hy_le).choose from dite_eq_left ⟨hyq, hy_le⟩]
      exact (hz_ex k y hy_le).choose_spec
  have hdist_lim : ∀ y y' : Y₁,
      Tendsto (fun k ↦ edist (hk k y) (hk k y')) atTop (𝓝 (edist y y')) := by
    intro y y'
    have hz_lim := tendsto_dist_of_isPointedGHApprox hfk_spec hr_zero
      (hzk_approx y) (hzk_approx y')
    have hreal : Tendsto (fun k ↦ dist (hk k y) (hk k y')) atTop (𝓝 (dist y y')) := by
      rw [Metric.tendsto_nhds] at hz_lim ⊢
      intro ε hε
      filter_upwards [hz_lim (ε / 2) (half_pos hε), hzk_approx y, hzk_approx y',
        hr_zero.eventually (gt_mem_nhds (half_pos hε))] with k hzk_d hy hy' hrk
      change r_k k < ε / 2 at hrk
      have hg_d := abs_lt.1 ((hgk_u k).2.1 (zk k y) hy.1 (zk k y') hy'.1)
      rw [Real.dist_eq, abs_lt] at hzk_d ⊢
      exact ⟨by linarith, by linarith⟩
    rw [edist_dist y y']
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun k ↦ by
      simp only [Function.comp_apply, edist_dist]
  obtain ⟨ψ, hψ, F, hF_lim, -⟩ :=
    TauCeti.tendsto_subseq_of_limsup_edist_le (T := Y₁) (X := Y₂) (l := 𝓝)
      edist_nhds_liminf_le (K := fun y ↦ closedBall q₂ (dist y q₁ + 3)) hhk_mem
      (fun y w hw ↦ by
        obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall q₂ (dist y q₁ + 3)).tendsto_subseq hw
        exact ⟨z, φ, hφ, hz⟩)
      (ω := edist) (fun s t ↦ by rw [(hdist_lim s t).limsup_eq])
      (fun t ↦ (tendsto_iff_edist_tendsto_0.1 tendsto_id).congr fun s ↦ edist_comm s t)
  exact ⟨F,
    fun s t ↦ tendsto_nhds_unique ((hF_lim s).edist (hF_lim t))
      ((hdist_lim s t).comp hψ.tendsto_atTop),
    tendsto_nhds_unique (hF_lim q₁) (by simpa only [hhk_q₁] using tendsto_const_nhds)⟩

/-- Pointed isometry uniqueness of proper pointed Gromov–Hausdorff limits: if a sequence of pointed
metric spaces converges in the pointed Gromov–Hausdorff sense to two proper pointed metric spaces
$(Y_1, q_1)$ and $(Y_2, q_2)$, then there exists a surjective isometry $\Phi : Y_1 \simeq_i Y_2$
with $\Phi(q_1) = q_2$. -/
theorem exists_isometryEquiv_of_tendstoPointedGH.{u}
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {p : ∀ n, X n}
    {Y₁ : Type*} [MetricSpace Y₁] [ProperSpace Y₁] {q₁ : Y₁}
    {Y₂ : Type*} [MetricSpace Y₂] [ProperSpace Y₂] {q₂ : Y₂}
    (h₁ : TendstoPointedGH X p q₁) (h₂ : TendstoPointedGH X p q₂) :
    ∃ Φ : Y₁ ≃ᵢ Y₂, Φ q₁ = q₂ := by
  obtain ⟨F, hF_isom, hFq⟩ := exists_pointed_isometry_of_tendstoPointedGH h₁ h₂
  obtain ⟨G, hG_isom, hGq⟩ := exists_pointed_isometry_of_tendstoPointedGH h₂ h₁
  let T : Y₁ → Y₁ := G ∘ F
  have hT_isom : Isometry T := hG_isom.comp hF_isom
  have hTq : T q₁ = q₁ := by simp only [T, Function.comp_apply, hFq, hGq]
  have hG_surj : Function.Surjective G := by
    intro y
    have hmaps : MapsTo T (closedBall q₁ (dist y q₁)) (closedBall q₁ (dist y q₁)) := fun z hz ↦ by
      rw [mem_closedBall] at hz ⊢
      calc dist (T z) q₁ = dist (T z) (T q₁) := by rw [hTq]
        _ = dist z q₁ := hT_isom.dist_eq z q₁
        _ ≤ dist y q₁ := hz
    have hy_mem : y ∈ T '' closedBall q₁ (dist y q₁) := by
      rw [(isCompact_closedBall q₁ (dist y q₁)).image_eq_self_of_isometry_mapsTo hT_isom hmaps]
      exact mem_closedBall.2 le_rfl
    obtain ⟨z, -, hzy⟩ := hy_mem
    exact ⟨F z, hzy⟩
  let eG : Y₂ ≃ᵢ Y₁ :=
    { toEquiv := Equiv.ofBijective G ⟨hG_isom.injective, hG_surj⟩
      isometry_toFun := hG_isom }
  exact ⟨eG.symm, eG.symm_apply_eq.2 (show q₁ = eG q₂ from hGq.symm)⟩

end Uniqueness

/-! ### Gromov's Pointed Precompactness Theorem -/

section Precompactness

private lemma exists_padded_net {Z : Type*} [PseudoMetricSpace Z] (p₀ : Z) {R δ : ℝ}
    (hR : 0 ≤ R) {S : Finset Z} {N : ℕ} (hS : S.card ≤ N)
    (hcov : closedBall p₀ R ⊆ ⋃ x ∈ S, ball x δ) :
    ∃ v : Fin (max 1 N) → Z,
      (∀ i, v i ∈ closedBall p₀ R) ∧ closedBall p₀ R ⊆ ⋃ i, ball (v i) (2 * δ) := by
  classical
  let e := S.equivFin
  let v : Fin (max 1 N) → Z := fun i ↦
    if hi : i.val < S.card then
      if hne : (closedBall p₀ R ∩ ball (e.symm ⟨i.val, hi⟩).val δ).Nonempty then hne.choose else p₀
    else p₀
  refine ⟨v, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [v]
    split_ifs with hi hne
    · exact hne.choose_spec.1
    · exact mem_closedBall_self hR
    · exact mem_closedBall_self hR
  · obtain ⟨s, hsS, hxs⟩ := mem_iUnion₂.1 (hcov hx)
    let j := e ⟨s, hsS⟩
    have hj_lt : j.val < max 1 N := j.isLt.trans_le (hS.trans (le_max_right 1 N))
    have hsymm : e.symm ⟨j.val, j.isLt⟩ = ⟨s, hsS⟩ := e.symm_apply_apply ⟨s, hsS⟩
    have hne' : (closedBall p₀ R ∩ ball (e.symm ⟨j.val, j.isLt⟩).val δ).Nonempty :=
      hsymm.symm ▸ ⟨x, hx, hxs⟩
    refine mem_iUnion.2 ⟨⟨j.val, hj_lt⟩, ?_⟩
    have hv_eq : v ⟨j.val, hj_lt⟩ = hne'.choose := by
      dsimp only [v]; rw [dite_eq_left j.isLt, dite_eq_left hne']
    rw [hv_eq, mem_ball]
    have hch : dist hne'.choose s < δ := by simpa only [hsymm, mem_ball] using hne'.choose_spec.2
    linarith [mem_ball.1 hxs, dist_triangle_right x hne'.choose s]

private lemma properSpace_of_finite_ball_covers {Z : Type*} [PseudoMetricSpace Z]
    [CompleteSpace Z] (p₀ : Z)
    (hnet : ∀ R > 0, ∀ δ > 0, ∃ s : Set Z, s.Finite ∧ closedBall p₀ R ⊆ ⋃ z ∈ s, ball z δ) :
    ProperSpace Z := by
  refine ProperSpace.of_isCompact_closedBall_of_le 1 fun x r _ ↦ ?_
  refine IsCompact.of_isClosed_subset ?_ isClosed_closedBall
    (s := closedBall p₀ (r + dist x p₀ + 1)) fun z hz ↦
      mem_closedBall.2 (by linarith [mem_closedBall.1 hz, dist_triangle z x p₀])
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨Metric.totallyBounded_iff.2 fun ε hε ↦ ?_, isClosed_closedBall.isComplete⟩
  exact hnet (r + dist x p₀ + 1) (by positivity) ε hε

private lemma exists_countable_limit_pseudometric.{u} {Idx : Type} [Countable Idx] [Nonempty Idx]
    {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)] (xpt : ∀ n, Idx → X n) (radBdd : Idx → ℝ)
    (p : ∀ n, X n) (hbd : ∀ n c, dist (xpt n c) (p n) ≤ radBdd c) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ dtil : Idx → Idx → ℝ,
      (∀ a b, Tendsto (fun k ↦ dist (xpt (φ k) a) (xpt (φ k) b)) atTop (𝓝 (dtil a b))) ∧
      (∀ a, dtil a a = 0) ∧ (∀ a b, dtil a b = dtil b a) ∧
      (∀ a b c, dtil a c ≤ dtil a b + dtil b c) := by
  obtain ⟨pairEnum, hpairEnum_surj⟩ := exists_surjective_nat (Idx × Idx)
  have hpair_bdd : ∀ (a b : Idx) (n : ℕ),
      dist (xpt n a) (xpt n b) ∈ Icc (0 : ℝ) (radBdd a + radBdd b) := fun a b n ↦
    ⟨dist_nonneg, (dist_triangle _ (p n) _).trans
      (by rw [dist_comm (p n)]; exact add_le_add (hbd n a) (hbd n b))⟩
  obtain ⟨φ, hφ, hconv_nat⟩ :=
    TauCeti.extraction_forall_exists_tendsto (X := ℝ) (l := 𝓝)
      (x := fun j n ↦ dist (xpt n (pairEnum j).1) (xpt n (pairEnum j).2)) fun j ψ _ ↦ by
        obtain ⟨y, -, ψ', hψ', hy⟩ := (isCompact_Icc (a := (0 : ℝ))
          (b := radBdd (pairEnum j).1 + radBdd (pairEnum j).2)).tendsto_subseq
          fun n ↦ hpair_bdd (pairEnum j).1 (pairEnum j).2 (ψ n)
        exact ⟨y, ψ', hψ', hy⟩
  have hconv : ∀ a b : Idx,
      ∃ d : ℝ, Tendsto (fun k ↦ dist (xpt (φ k) a) (xpt (φ k) b)) atTop (𝓝 d) := fun a b ↦ by
    obtain ⟨j, hj⟩ := hpairEnum_surj (a, b)
    obtain ⟨d, hd⟩ := hconv_nat j
    exact ⟨d, hd.congr fun k ↦ by rw [hj]⟩
  choose dtil hdtil using hconv
  refine ⟨φ, hφ, dtil, hdtil,
    fun a ↦ tendsto_nhds_unique (hdtil a a) (by simp only [dist_self]; exact tendsto_const_nhds),
    fun a b ↦ tendsto_nhds_unique (hdtil a b) (by simpa only [dist_comm] using hdtil b a),
    fun a b c ↦ le_of_tendsto_of_tendsto (hdtil a c) ((hdtil a b).add (hdtil b c))
      (Eventually.of_forall fun _ ↦ dist_triangle _ _ _)⟩

/-- Gromov's pointed precompactness theorem: if a sequence of pointed metric spaces
$(X_n, p_n)_{n \in \mathbb{N}}$ admits a uniform bound $N(R, \varepsilon)$ on the number of open
$\varepsilon$-balls needed to cover $\overline{B}_{X_n}(p_n, R)$ for every $R, \varepsilon > 0$,
then there exist a strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ and a
pointed proper metric space $(X_\infty, p_\infty)$ to which $(X_{\varphi(k)}, p_{\varphi(k)})$
converges in the pointed Gromov–Hausdorff sense. -/
theorem exists_subseq_tendstoPointedGH_of_cover.{u} (X : ℕ → Type u) [∀ n, MetricSpace (X n)]
    (p : ∀ n, X n)
    (hcov : ∀ R > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ,
      ∃ S : Finset (X n), S.card ≤ N ∧ closedBall (p n) R ⊆ ⋃ x ∈ S, ball x ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (instY : MetricSpace Y),
        @ProperSpace Y instY.toPseudoMetricSpace ∧ ∃ q : Y,
          @TendstoPointedGH _ inferInstance (fun k ↦ p (φ k)) Y
            instY.toPseudoMetricSpace q := by
  classical
  choose Nraw hNraw using fun m : ℕ ↦
    hcov (m + 1 : ℝ) (by positivity) ((1 / 2 : ℝ) ^ (m + 2)) (by positivity)
  let K : ℕ → ℕ := fun m ↦ max 1 (Nraw m)
  have hnet_all : ∀ (m n : ℕ), ∃ v : Fin (K m) → X n,
      (∀ i, v i ∈ closedBall (p n) (m + 1 : ℝ)) ∧
      closedBall (p n) (m + 1 : ℝ) ⊆ ⋃ i, ball (v i) ((1 / 2 : ℝ) ^ (m + 1)) := by
    intro m n
    obtain ⟨S, hScard, hScov⟩ := hNraw m n
    obtain ⟨v, hv_mem, hv_cov⟩ := exists_padded_net (p n) (by positivity) hScard hScov
    refine ⟨v, hv_mem, hv_cov.trans (iUnion_mono fun _ ↦ ball_subset_ball ?_)⟩
    ring_nf; exact le_rfl
  choose vnet hv_mem hv_cov using hnet_all
  let Idx : Type := Option (Σ m : ℕ, Fin (K m))
  let xpt : ∀ n : ℕ, Idx → X n
    | n, none => p n
    | n, some ⟨m, i⟩ => vnet m n i
  let radBdd : Idx → ℝ
    | none => 0
    | some ⟨m, _⟩ => m + 1
  obtain ⟨φ, hφ, dtil, hdtil, hdtil_self, hdtil_comm, hdtil_tri⟩ :=
    exists_countable_limit_pseudometric xpt radBdd p fun n c ↦ by
      cases c with
      | none => simp [xpt, radBdd]
      | some mi => exact mem_closedBall.1 (hv_mem mi.1 n mi.2)
  let _ : PseudoMetricSpace Idx :=
    { dist := dtil, dist_self := hdtil_self, dist_comm := hdtil_comm, dist_triangle := hdtil_tri }
  let X_inf : Type := UniformSpace.Completion Idx
  let π : Idx → X_inf := UniformSpace.Completion.coe'
  have hπ_isom : Isometry π := UniformSpace.Completion.coe_isometry
  let p_inf : X_inf := π none
  have hfin_net : ∀ (R δ : ℝ), 0 < R → 0 < δ →
      ∃ m : ℕ, R + 1 < (m + 1 : ℝ) ∧ ((1 / 2 : ℝ) ^ (m + 1)) < δ / 2 ∧
        closedBall p_inf R ⊆
          ⋃ z ∈ insert p_inf (Set.range fun i : Fin (K m) ↦ π (some ⟨m, i⟩)), ball z δ := by
    intro R δ hR hδ
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (R + 1)
    obtain ⟨m₂, hm₂⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
    let m := max m₁ m₂
    have hmR : R + 1 < (m + 1 : ℝ) := by
      linarith [show (m₁ : ℝ) ≤ m from Nat.cast_le.2 (le_max_left _ _)]
    have hmδ : ((1 / 2 : ℝ) ^ (m + 1)) < δ / 2 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num)
        ((le_max_right m₁ m₂).trans m.le_succ)).trans_lt hm₂
    refine ⟨m, hmR, hmδ, fun w hw ↦ ?_⟩
    set r_m := ((1 / 2 : ℝ) ^ (m + 1))
    obtain ⟨b, hb_dist⟩ := Metric.denseRange_iff.1
      (UniformSpace.Completion.denseRange_coe (α := Idx)) w r_m (by positivity)
    have hb_rad : dtil none b < m + 1 := by
      have htri : dist p_inf (π b) ≤ dist p_inf w + dist w (π b) := dist_triangle _ _ _
      rw [hπ_isom.dist_eq, dist_comm p_inf w] at htri
      change dtil none b ≤ dist w p_inf + dist w (π b) at htri
      linarith [mem_closedBall.1 hw, hb_dist,
        (pow_le_one₀ (by positivity) (by norm_num) : r_m ≤ 1)]
    have hb_ev : ∀ᶠ k in atTop, xpt (φ k) b ∈ closedBall (p (φ k)) (m + 1 : ℝ) := by
      filter_upwards [(hdtil none b).eventually (gt_mem_nhds hb_rad)] with k hk
      rw [mem_closedBall, dist_comm]
      exact hk.le
    have hpig : ∃ i : Fin (K m), ∃ᶠ k in atTop, dist (xpt (φ k) b) (vnet m (φ k) i) < r_m := by
      by_contra! hno
      obtain ⟨k, hk_mem, hk_ge⟩ := (hb_ev.and (eventually_all.2 hno)).exists
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hv_cov m (φ k) hk_mem)
      exact (hk_ge i).not_gt (mem_ball.1 hi)
    obtain ⟨i, hfreq⟩ := hpig
    have hd_ib : dtil (some ⟨m, i⟩) b ≤ r_m :=
      le_of_tendsto_of_frequently (hdtil (some ⟨m, i⟩) b)
        (hfreq.mono fun k hk ↦ by simpa only [xpt, dist_comm] using hk.le)
    refine mem_iUnion₂.2 ⟨π (some ⟨m, i⟩), mem_insert_of_mem _ ⟨i, rfl⟩, mem_ball.2 ?_⟩
    have htri : dist w (π (some ⟨m, i⟩)) ≤ dist w (π b) + dist (π b) (π (some ⟨m, i⟩)) :=
      dist_triangle _ _ _
    rw [hπ_isom.dist_eq] at htri
    change dist w (π (some ⟨m, i⟩)) ≤ dist w (π b) + dtil b (some ⟨m, i⟩) at htri
    linarith [hdtil_comm b (some ⟨m, i⟩)]
  have hproper : ProperSpace X_inf := properSpace_of_finite_ball_covers p_inf fun R hR δ hδ ↦ by
    obtain ⟨m, -, -, hcov_m⟩ := hfin_net R δ hR hδ
    exact ⟨insert p_inf (Set.range fun i : Fin (K m) ↦ π (some ⟨m, i⟩)),
      (Set.finite_range _).insert p_inf, hcov_m⟩
  refine ⟨φ, hφ, X_inf, inferInstance, hproper, p_inf,
    tendstoPointedGH_iff.2 fun R hR ε hε ↦ ?_⟩
  obtain ⟨m, hmR, hmε, hcov_m⟩ := hfin_net R (ε / 2) hR (half_pos hε)
  set r_m := ((1 / 2 : ℝ) ^ (m + 1))
  have hr_m_lt : r_m < ε / 4 := by linarith
  let finSet : Finset Idx :=
    insert none (Finset.univ.image fun i : Fin (K m) ↦ (some ⟨m, i⟩ : Idx))
  have hfin_unif : ∀ᶠ k in atTop, ∀ a ∈ finSet, ∀ b ∈ finSet,
      |dist (xpt (φ k) a) (xpt (φ k) b) - dtil a b| < ε / 4 :=
    (eventually_all_finset finSet).2 fun a _ ↦ (eventually_all_finset finSet).2 fun b _ ↦ by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 (hdtil a b) (ε / 4) (by positivity)
  filter_upwards [hfin_unif] with k hk_unif
  have hx_cov : ∀ x ∈ closedBall (p (φ k)) R, ∃ i : Fin (K m), dist x (vnet m (φ k) i) < r_m :=
    fun x hx ↦ by
      have hx' : x ∈ closedBall (p (φ k)) (m + 1 : ℝ) :=
        closedBall_subset_closedBall (by linarith) hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hv_cov m (φ k) hx')
      exact ⟨i, mem_ball.1 hi⟩
  let α_of : X (φ k) → Idx := fun x ↦
    if hx : x ≠ p (φ k) ∧ x ∈ closedBall (p (φ k)) R then some ⟨m, (hx_cov x hx.2).choose⟩ else none
  have hα_mem : ∀ x, α_of x ∈ finSet := fun x ↦ by
    dsimp only [α_of]; split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_insert_self _ _
  have hα_dist : ∀ x ∈ closedBall (p (φ k)) R, dist x (xpt (φ k) (α_of x)) < r_m := fun x hx ↦ by
    by_cases hxp : x = p (φ k)
    · rw [hxp, show α_of (p (φ k)) = none by simp [α_of]]
      simpa only [xpt, dist_self] using (by positivity : 0 < r_m)
    · rw [show α_of x = some ⟨m, (hx_cov x hx).choose⟩ from dite_eq_left ⟨hxp, hx⟩]
      exact (hx_cov x hx).choose_spec
  let fk : X (φ k) → X_inf := fun x ↦ π (α_of x)
  refine ⟨fk, isPointedGHApprox_iff.2 ⟨by simp [fk, α_of, p_inf], fun x hx x' hx' ↦ ?_,
    fun y hy ↦ ?_⟩⟩
  · rw [show dist (fk x) (fk x') = dtil (α_of x) (α_of x') from hπ_isom.dist_eq _ _]
    have h_unif := abs_lt.1 (hk_unif (α_of x) (hα_mem x) (α_of x') (hα_mem x'))
    have htri1 := dist_triangle4 x (xpt (φ k) (α_of x)) (xpt (φ k) (α_of x')) x'
    have htri2 := dist_triangle4 (xpt (φ k) (α_of x)) x x' (xpt (φ k) (α_of x'))
    rw [dist_comm (xpt (φ k) (α_of x')) x'] at htri1
    rw [dist_comm (xpt (φ k) (α_of x)) x] at htri2
    exact abs_lt.2 ⟨by linarith [hα_dist x hx, hα_dist x' hx'],
      by linarith [hα_dist x hx, hα_dist x' hx']⟩
  · have hyR : y ∈ closedBall p_inf R := closedBall_subset_closedBall (by linarith) hy
    obtain ⟨z, hz_mem, hyz⟩ := mem_iUnion₂.1 (hcov_m hyR)
    rcases mem_insert_iff.1 hz_mem with rfl | ⟨i, rfl⟩
    · refine ⟨p (φ k), mem_closedBall_self hR.le, ?_⟩
      rw [show fk (p (φ k)) = p_inf by simp [fk, α_of, p_inf], dist_comm]
      exact (mem_ball.1 hyz).trans (half_lt_self hε)
    · set a : Idx := some ⟨m, i⟩
      have ha_fin : a ∈ finSet :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have htri_a : dtil a none ≤ dist y (π a) + dist y p_inf := by
        have ht := dist_triangle (π a) y p_inf
        rwa [hπ_isom.dist_eq, dist_comm (π a) y] at ht
      have hx_in_R : xpt (φ k) a ∈ closedBall (p (φ k)) R := by
        have h_unif := abs_lt.1 (hk_unif a ha_fin none (Finset.mem_insert_self _ _))
        exact mem_closedBall.2 (show dist (xpt (φ k) a) (xpt (φ k) none) ≤ R by
          linarith [mem_closedBall.1 hy, mem_ball.1 hyz])
      refine ⟨xpt (φ k) a, hx_in_R, ?_⟩
      have h_unif := abs_lt.1 (hk_unif a ha_fin (α_of (xpt (φ k) a)) (hα_mem _))
      have hfk_a : dist (fk (xpt (φ k) a)) (π a) < r_m + ε / 4 := by
        rw [show fk (xpt (φ k) a) = π (α_of (xpt (φ k) a)) from rfl, hπ_isom.dist_eq]
        change dtil (α_of (xpt (φ k) a)) a < r_m + ε / 4
        linarith [hdtil_comm (α_of (xpt (φ k) a)) a, hα_dist (xpt (φ k) a) hx_in_R]
      linarith [dist_triangle (fk (xpt (φ k) a)) (π a) y, dist_comm y (π a) ▸ mem_ball.1 hyz]

end Precompactness

end GromovHausdorff

end
