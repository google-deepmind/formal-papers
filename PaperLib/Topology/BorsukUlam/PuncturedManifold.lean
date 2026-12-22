module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace

import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Topology.ConnectedComponents

/-!
# Connectedness of Finitely Punctured Euclidean Sets and Manifolds

In Euclidean space $\mathbb{R}^m$ of dimension $m \ge 2$, every vector $u \in \mathbb{R}^m$ admits
an explicit nonzero orthogonal vector `orthoTransverseVec` supported in the first two coordinates.
Perturbing midpoints along `orthoTransverseVec` shows that removing any finite set $F$ from a
nonempty open convex subset $C \subseteq \mathbb{R}^m$ preserves path-connectedness. Passing
through coordinate charts (and bridging `TauCeti.isPathConnected_ball_sdiff_singleton` and
`TauCeti.isPreconnected_compl_of_isDiscrete`) extends connectedness and path-connectedness to
closed-discrete complements on connected topological $m$-manifolds and to finitely punctured
connected open subsets of topological $m$-manifolds ($m \ge 2$).

## Main declarations

- `orthoTransverseVec`, `orthoTransverseVec_def`, `orthoTransverseVec_apply`,
  `orthoTransverseVec_zero`, `inner_orthoTransverseVec_right`, `inner_orthoTransverseVec_left`,
  `orthoTransverseVec_ne_zero`, `right_eq_zero_of_smul_add_smul_orthoTransverseVec`,
  `left_eq_zero_of_smul_add_smul_orthoTransverseVec`, `linearIndependent_orthoTransverseVec`:
  explicit nonzero orthogonal vector in the $(e_0, e_1)$-plane of $\mathbb{R}^m$ ($2 \le m$) and
  its coordinate, orthogonality, and linear independence API.
- `IsOpen.isPathConnected_diff_finite`, `isPathConnected_ball_diff_finite`,
  `isConnected_ball_diff_finite`, `isPreconnected_ball_diff_finite`,
  `isPathConnected_ball_diff_singleton`, `isConnected_ball_diff_singleton`,
  `isPathConnected_univ_diff_finite`, `isConnected_univ_diff_finite`,
  `isPathConnected_compl_singleton_euclideanSpace`,
  `isConnected_compl_singleton_euclideanSpace`: path-connectedness and connectedness of finitely
  punctured nonempty open convex sets, open balls, and $\mathbb{R}^m$ ($2 \le m$).
- `ChartedSpace.exists_mem_nhds_subset_isConnected_sdiff_singleton`,
  `ChartedSpace.isPreconnected_compl_of_isDiscrete`,
  `ChartedSpace.isConnected_compl_of_isDiscrete`,
  `ChartedSpace.isPathConnected_compl_of_isDiscrete`,
  `ChartedSpace.isConnected_open_diff_singleton`, `ChartedSpace.isConnected_open_diff_finite`,
  `ChartedSpace.isPathConnected_open_diff_finite`,
  `ChartedSpace.isPathConnected_open_diff_singleton`, `ChartedSpace.isConnected_univ_diff_finite`,
  `ChartedSpace.isPathConnected_univ_diff_finite`,
  `ChartedSpace.connectedSpace_subtype_univ_diff_finite`,
  `ChartedSpace.isConnected_compl_singleton`, `ChartedSpace.isPathConnected_compl_singleton`,
  `ChartedSpace.connectedSpace_compl_singleton`: closed-discrete and finite-puncture connectedness
  and path-connectedness on topological $m$-manifolds ($2 \le m$).
- `nontrivial_ball_diff_pair_euclideanTwo`, `isPathConnected_ball_diff_pair_euclideanTwo`,
  `not_isConnected_compl_singleton_euclideanOne`: concrete `[Nontrivial]` two-dimensional
  witnesses and one-dimensional sharpness of $2 \le m$.

## Source correspondence

- `thm:punctured_euclidean_ball_connected`: `orthoTransverseVec`, `orthoTransverseVec_def`,
  `orthoTransverseVec_apply`, `orthoTransverseVec_ne_zero`,
  `right_eq_zero_of_smul_add_smul_orthoTransverseVec`,
  `left_eq_zero_of_smul_add_smul_orthoTransverseVec`, `IsOpen.isPathConnected_diff_finite`,
  `isPathConnected_ball_diff_finite`, `isConnected_ball_diff_finite`,
  `isPreconnected_ball_diff_finite`, `isPathConnected_ball_diff_singleton`,
  `isConnected_ball_diff_singleton`, `isPathConnected_univ_diff_finite`,
  `isConnected_univ_diff_finite`, `isPathConnected_compl_singleton_euclideanSpace`,
  `isConnected_compl_singleton_euclideanSpace`
- `thm:punctured_manifold_connected`: `ChartedSpace.isConnected_open_diff_singleton`,
  `ChartedSpace.isConnected_open_diff_finite`, `ChartedSpace.isPathConnected_open_diff_finite`,
  `ChartedSpace.isPathConnected_open_diff_singleton`, `ChartedSpace.isConnected_univ_diff_finite`,
  `ChartedSpace.isPathConnected_univ_diff_finite`,
  `ChartedSpace.connectedSpace_subtype_univ_diff_finite`,
  `ChartedSpace.isConnected_compl_singleton`, `ChartedSpace.isPathConnected_compl_singleton`,
  `ChartedSpace.connectedSpace_compl_singleton`
- `prop:nontrivial_local_invariance_witnesses`: `nontrivial_ball_diff_pair_euclideanTwo`,
  `isPathConnected_ball_diff_pair_euclideanTwo`, `not_isConnected_compl_singleton_euclideanOne`
-/

public section

open scoped Topology

section OrthoTransverseVec

variable {m : ℕ}

/-- Explicit nonzero vector in $\mathbb{R}^m$ ($2 \le m$) orthogonal to $u \in \mathbb{R}^m$ in the
first two coordinates: equals $e_0$ when $u_0 = u_1 = 0$, and $-u_1 e_0 + u_0 e_1$ otherwise. -/
noncomputable def orthoTransverseVec (hm : 2 ≤ m) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦
    if u ⟨0, by omega⟩ = 0 ∧ u ⟨1, by omega⟩ = 0 then
      if j.val = 0 then 1 else 0
    else
      if j.val = 0 then -u ⟨1, by omega⟩ else if j.val = 1 then u ⟨0, by omega⟩ else 0

/-- Explicit formula for `orthoTransverseVec` on $\mathbb{R}^m$ ($2 \le m$). -/
lemma orthoTransverseVec_def (hm : 2 ≤ m) (u : EuclideanSpace ℝ (Fin m)) :
    orthoTransverseVec hm u =
      WithLp.toLp 2 fun j : Fin m ↦
        if u ⟨0, by omega⟩ = 0 ∧ u ⟨1, by omega⟩ = 0 then
          if j.val = 0 then 1 else 0
        else
          if j.val = 0 then -u ⟨1, by omega⟩ else if j.val = 1 then u ⟨0, by omega⟩ else 0 := by
  rfl

/-- Coordinate evaluation of `orthoTransverseVec` at $j \in \mathrm{Fin}\,m$. -/
@[simp, grind =]
lemma orthoTransverseVec_apply (hm : 2 ≤ m) (u : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    orthoTransverseVec hm u j =
      if u ⟨0, by omega⟩ = 0 ∧ u ⟨1, by omega⟩ = 0 then
        if j.val = 0 then 1 else 0
      else
        if j.val = 0 then -u ⟨1, by omega⟩ else if j.val = 1 then u ⟨0, by omega⟩ else 0 := by
  rfl

/-- At the zero vector in $\mathbb{R}^m$ ($2 \le m$), `orthoTransverseVec` evaluates to the first
standard basis vector $e_0$. -/
@[simp, grind =]
lemma orthoTransverseVec_zero (hm : 2 ≤ m) :
    orthoTransverseVec hm 0 = PiLp.single 2 (⟨0, by omega⟩ : Fin m) 1 := by
  ext j
  simp only [orthoTransverseVec_apply, PiLp.zero_apply, and_self, ↓reduceIte, PiLp.single_apply,
    Fin.ext_iff]

/-- When $u_0 = u_1 = 0$, coordinate $0$ of `orthoTransverseVec hm u` equals $1$. -/
lemma orthoTransverseVec_apply_zero_of_eq_zero (hm : 2 ≤ m) {u : EuclideanSpace ℝ (Fin m)}
    (h0 : u ⟨0, by omega⟩ = 0) (h1 : u ⟨1, by omega⟩ = 0) :
    orthoTransverseVec hm u ⟨0, by omega⟩ = 1 := by
  simp only [orthoTransverseVec_apply, h0, h1, and_self, ↓reduceIte]

/-- When $(u_0, u_1) \neq (0, 0)$, coordinate $0$ of `orthoTransverseVec hm u` equals $-u_1$. -/
lemma orthoTransverseVec_apply_zero_of_not_and (hm : 2 ≤ m) {u : EuclideanSpace ℝ (Fin m)}
    (h : ¬ (u ⟨0, by omega⟩ = 0 ∧ u ⟨1, by omega⟩ = 0)) :
    orthoTransverseVec hm u ⟨0, by omega⟩ = -u ⟨1, by omega⟩ := by
  simp only [orthoTransverseVec_apply, h, ↓reduceIte]

/-- When $(u_0, u_1) \neq (0, 0)$, coordinate $1$ of `orthoTransverseVec hm u` equals $u_0$. -/
lemma orthoTransverseVec_apply_one_of_not_and (hm : 2 ≤ m) {u : EuclideanSpace ℝ (Fin m)}
    (h : ¬ (u ⟨0, by omega⟩ = 0 ∧ u ⟨1, by omega⟩ = 0)) :
    orthoTransverseVec hm u ⟨1, by omega⟩ = u ⟨0, by omega⟩ := by
  simp only [orthoTransverseVec_apply, h, ↓reduceIte, one_ne_zero]

/-- Every coordinate $j \ge 2$ of `orthoTransverseVec hm u` vanishes. -/
lemma orthoTransverseVec_apply_of_two_le (hm : 2 ≤ m) (u : EuclideanSpace ℝ (Fin m))
    {j : Fin m} (hj : 2 ≤ j.val) : orthoTransverseVec hm u j = 0 := by
  have hj0 : j.val ≠ 0 := by omega
  have hj1 : j.val ≠ 1 := by omega
  simp only [orthoTransverseVec_apply, hj0, hj1, ↓reduceIte, ite_self]

/-- For every $u \in \mathbb{R}^m$ ($2 \le m$), `orthoTransverseVec hm u` is orthogonal to $u$ on
the right. -/
@[simp, grind =]
lemma inner_orthoTransverseVec_right (hm : 2 ≤ m) (u : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u (orthoTransverseVec hm u) = 0 := by
  rw [PiLp.inner_apply]
  have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hpair fun j _ hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hj
    rw [orthoTransverseVec_apply_of_two_le hm u (by omega), inner_zero_right]]
  rw [Finset.sum_pair (by simp [Fin.ext_iff])]
  by_cases h01 : u ⟨0, by omega⟩ = 0 ∧ u ⟨1, by omega⟩ = 0
  · simp only [RCLike.inner_apply, conj_trivial, orthoTransverseVec_apply, h01, and_self,
      ↓reduceIte, mul_zero, add_zero]
  · simp only [RCLike.inner_apply, conj_trivial, orthoTransverseVec_apply, h01, ↓reduceIte,
      one_ne_zero]
    ring

/-- For every $u \in \mathbb{R}^m$ ($2 \le m$), `orthoTransverseVec hm u` is orthogonal to $u$ on
the left. -/
@[simp, grind =]
lemma inner_orthoTransverseVec_left (hm : 2 ≤ m) (u : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (orthoTransverseVec hm u) u = 0 := by
  rw [real_inner_comm, inner_orthoTransverseVec_right]

/-- For $2 \le m$, `orthoTransverseVec hm u` is nonzero for every $u \in \mathbb{R}^m$. -/
lemma orthoTransverseVec_ne_zero (hm : 2 ≤ m) (u : EuclideanSpace ℝ (Fin m)) :
    orthoTransverseVec hm u ≠ 0 := by
  intro hzero
  have hc₀ := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w ⟨0, by omega⟩) hzero
  have hc₁ := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w ⟨1, by omega⟩) hzero
  by_cases h01 : u ⟨0, by omega⟩ = 0 ∧ u ⟨1, by omega⟩ = 0
  · simp only [orthoTransverseVec_apply, h01, and_self, ↓reduceIte, PiLp.zero_apply,
      one_ne_zero] at hc₀
  · simp only [orthoTransverseVec_apply, h01, ↓reduceIte, PiLp.zero_apply, one_ne_zero,
      neg_eq_zero] at hc₀ hc₁
    exact h01 ⟨hc₁, hc₀⟩

/-- If $\alpha u + \beta \cdot \mathrm{orthoTransverseVec}(u) = 0$ in $\mathbb{R}^m$ ($2 \le m$),
then $\beta = 0$. -/
lemma right_eq_zero_of_smul_add_smul_orthoTransverseVec (hm : 2 ≤ m)
    {u : EuclideanSpace ℝ (Fin m)} {α β : ℝ}
    (hlin : α • u + β • orthoTransverseVec hm u = 0) : β = 0 := by
  have hc₀ := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w ⟨0, by omega⟩) hlin
  have hc₁ := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w ⟨1, by omega⟩) hlin
  by_cases h01 : u ⟨0, by omega⟩ = 0 ∧ u ⟨1, by omega⟩ = 0
  · simpa only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      orthoTransverseVec_apply, h01, and_self, ↓reduceIte, mul_zero, zero_add, mul_one] using hc₀
  · have hc₀' : α * u ⟨0, by omega⟩ + β * (-u ⟨1, by omega⟩) = 0 := by
      simpa only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        orthoTransverseVec_apply, h01, ↓reduceIte] using hc₀
    have hc₁' : α * u ⟨1, by omega⟩ + β * u ⟨0, by omega⟩ = 0 := by
      simpa only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        orthoTransverseVec_apply, h01, ↓reduceIte, one_ne_zero] using hc₁
    have hsq_pos : 0 < (u ⟨0, by omega⟩) ^ 2 + (u ⟨1, by omega⟩) ^ 2 := by
      by_contra hle
      exact h01 ⟨by nlinarith, by nlinarith⟩
    have hprod : β * ((u ⟨0, by omega⟩) ^ 2 + (u ⟨1, by omega⟩) ^ 2) = 0 := by
      linear_combination -u ⟨1, by omega⟩ * hc₀' + u ⟨0, by omega⟩ * hc₁'
    exact (mul_eq_zero.mp hprod).resolve_right hsq_pos.ne'

/-- If $u \neq 0$ and $\alpha u + \beta \cdot \mathrm{orthoTransverseVec}(u) = 0$ in $\mathbb{R}^m$
($2 \le m$), then $\alpha = 0$. -/
lemma left_eq_zero_of_smul_add_smul_orthoTransverseVec (hm : 2 ≤ m)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) {α β : ℝ}
    (hlin : α • u + β • orthoTransverseVec hm u = 0) : α = 0 := by
  have hβ : β = 0 := right_eq_zero_of_smul_add_smul_orthoTransverseVec hm hlin
  rw [hβ, zero_smul, add_zero] at hlin
  exact (smul_eq_zero.mp hlin).resolve_right hu

/-- For every nonzero vector $u \in \mathbb{R}^m$ ($2 \le m$), the pair
$(u, \mathrm{orthoTransverseVec}(u))$ is linearly independent over $\mathbb{R}$. -/
lemma linearIndependent_orthoTransverseVec (hm : 2 ≤ m) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ≠ 0) : LinearIndependent ℝ ![u, orthoTransverseVec hm u] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hg
  fin_cases i
  · exact left_eq_zero_of_smul_add_smul_orthoTransverseVec hm hu hg
  · exact right_eq_zero_of_smul_add_smul_orthoTransverseVec hm hg

end OrthoTransverseVec

section PuncturedEuclideanConnectedness

private lemma exists_mem_Ioo_notMem_finite {η : ℝ} (hη : 0 < η) {T : Set ℝ} (hT : T.Finite) :
    ∃ t ∈ Set.Ioo 0 η, t ∉ T := by
  classical
  let B : Finset ℝ := hT.toFinset
  let τ : Fin (B.card + 1) → ℝ := fun k ↦ η / ((k.val : ℝ) + 2)
  have hτ_inj : Function.Injective τ := by
    intro k₁ k₂ heq
    have hd₁ : (0 : ℝ) < (k₁.val : ℝ) + 2 := by positivity
    have hd₂ : (0 : ℝ) < (k₂.val : ℝ) + 2 := by positivity
    dsimp only [τ] at heq
    rw [div_eq_div_iff hd₁.ne' hd₂.ne'] at heq
    have hk_eq := mul_left_cancel₀ hη.ne' heq
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  have hcard : B.card < (Finset.univ.image τ).card := by
    rw [Finset.card_image_of_injective _ hτ_inj, Finset.card_fin]
    omega
  obtain ⟨t, ht_img, ht_notB⟩ := Finset.not_subset.mp
    (fun hsub ↦ (not_le_of_gt hcard) (Finset.card_le_card hsub))
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht_img
  have hk_den : (1 : ℝ) < (k.val : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
  exact ⟨τ k, ⟨div_pos hη (by linarith), div_lt_self hη hk_den⟩,
    fun h ↦ ht_notB (hT.mem_toFinset.mpr h)⟩

private lemma joinedIn_of_affine_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {a b : E} (hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • a + s • b ∈ S) :
    JoinedIn S a b :=
  ⟨{ toFun := fun s : unitInterval ↦ (1 - (s : ℝ)) • a + (s : ℝ) • b
     continuous_toFun := ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
       (continuous_subtypeVal.smul continuous_const)
     source' := by simp
     target' := by simp }, fun s ↦ hseg (s : ℝ) s.property.1 s.property.2⟩

variable {m : ℕ}

private lemma finite_bad_midpoint_cone {F : Set (EuclideanSpace ℝ (Fin m))}
    (hF : F.Finite) {p q v : EuclideanSpace ℝ (Fin m)} (hpF : p ∉ F)
    (hind_left : ∀ α β : ℝ, α • (q - p) + β • v = 0 → α = 0)
    (hind_right : ∀ α β : ℝ, α • (q - p) + β • v = 0 → β = 0) :
    {t : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (1 - s) • p + s • (((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) + t • v) ∈ F}.Finite := by
  classical
  let Bad := {t : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
    (1 - s) • p + s • (((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) + t • v) ∈ F}
  let fn : ↥Bad → ↥F := fun t ↦
    ⟨(1 - t.property.choose) • p + t.property.choose • (((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) +
      t.val • v),
      t.property.choose_spec.2.2⟩
  have hfn_inj : Function.Injective fn := by
    intro t₁ t₂ heq
    have hs₁ := t₁.property.choose_spec
    set s₁ := t₁.property.choose
    set s₂ := t₂.property.choose
    have hs₁_pos : 0 < s₁ := (eq_or_lt_of_le hs₁.1).resolve_left fun hs0 ↦ hpF (by
      have hmem := hs₁.2.2
      rwa [← hs0, sub_zero, one_smul, zero_smul, add_zero] at hmem)
    have hcomb : ((s₁ - s₂) / 2) • (q - p) + (s₁ * t₁.val - s₂ * t₂.val) • v = 0 := by
      have hid : ((1 - s₁) • p + s₁ • (((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) + t₁.val • v)) -
          ((1 - s₂) • p + s₂ • (((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) + t₂.val • v)) =
          ((s₁ - s₂) / 2) • (q - p) + (s₁ * t₁.val - s₂ * t₂.val) • v := by module
      rw [← hid, sub_eq_zero]
      exact congrArg Subtype.val heq
    have hs_eq : s₁ = s₂ := by linarith [hind_left _ _ hcomb]
    have hβ := hind_right _ _ hcomb
    rw [hs_eq] at hβ
    have hs₂_pos : 0 < s₂ := hs_eq ▸ hs₁_pos
    exact Subtype.ext (by nlinarith)
  have : Finite ↥F := hF.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective fn hfn_inj)

/-- Any nonempty open convex subset $C$ of $\mathbb{R}^m$ ($2 \le m$) punctured at a finite set $F$
is path-connected. -/
theorem IsOpen.isPathConnected_diff_finite (hm : 2 ≤ m)
    {C F : Set (EuclideanSpace ℝ (Fin m))} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hC_ne : C.Nonempty) (hF : F.Finite) : IsPathConnected (C \ F) := by
  obtain ⟨c₀, hc₀⟩ := hC_ne
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hC_open c₀ hc₀
  let v₀ := orthoTransverseVec hm 0
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr (orthoTransverseVec_ne_zero hm 0)
  have hT₀_fin : {t : ℝ | c₀ + t • v₀ ∈ F}.Finite := hF.preimage fun t₁ _ t₂ _ heq ↦
    smul_left_injective ℝ (orthoTransverseVec_ne_zero hm 0) (add_left_cancel heq)
  obtain ⟨t₀, ht₀_Ioo, ht₀_not⟩ := exists_mem_Ioo_notMem_finite (div_pos hr₀_pos hv₀_pos) hT₀_fin
  have ha₀_C : c₀ + t₀ • v₀ ∈ C := hr₀_sub (by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht₀_Ioo.1.le]
    exact (lt_div_iff₀ hv₀_pos).mp ht₀_Ioo.2)
  refine ⟨c₀ + t₀ • v₀, ⟨ha₀_C, ht₀_not⟩, fun b hb ↦ ?_⟩
  set a := c₀ + t₀ • v₀
  have ha : a ∈ C \ F := ⟨ha₀_C, ht₀_not⟩
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl ha
  · let c : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hC_open c
      (hC_conv ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num))
    let u := b - a
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hab.symm
    let v := orthoTransverseVec hm u
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (orthoTransverseVec_ne_zero hm u)
    have hflip : ∀ α β : ℝ, (-α) • u + β • v = α • (a - b) + β • v := fun α β ↦ by
      dsimp only [u]
      module
    have hBadA := finite_bad_midpoint_cone hF ha.2
      (fun α β h ↦ left_eq_zero_of_smul_add_smul_orthoTransverseVec hm hu_ne h)
      (fun α β h ↦ right_eq_zero_of_smul_add_smul_orthoTransverseVec hm h)
    have hBadB' := finite_bad_midpoint_cone (p := b) (q := a) (v := v) hF hb.2
      (fun α β h ↦ neg_eq_zero.mp (left_eq_zero_of_smul_add_smul_orthoTransverseVec hm hu_ne
        (by rw [hflip, h])))
      (fun α β h ↦ right_eq_zero_of_smul_add_smul_orthoTransverseVec hm (α := -α)
        (by rw [hflip, h]))
    obtain ⟨t, ht_Ioo, ht_good⟩ :=
      exists_mem_Ioo_notMem_finite (div_pos hδ_pos hv_pos) (hBadA.union hBadB')
    have hz_C : c + t • v ∈ C := hδ_sub (by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_Ioo.1.le]
      exact (lt_div_iff₀ hv_pos).mp ht_Ioo.2)
    refine (joinedIn_of_affine_segment (S := C \ F) fun s hs0 hs1 ↦ ⟨hC_conv ha.1 hz_C
      (by linarith) hs0 (by ring), fun hmemF ↦ ht_good (Or.inl ⟨s, hs0, hs1, hmemF⟩)⟩).trans
      (joinedIn_of_affine_segment (S := C \ F) fun s hs0 hs1 ↦ ⟨hC_conv hz_C hb.1 (by linarith) hs0
        (by ring), fun hmemF ↦ ht_good (Or.inr ⟨1 - s, by linarith, by linarith, ?_⟩)⟩)
    have hid : (1 - (1 - s)) • b + (1 - s) • (((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • a) + t • v) =
        (1 - s) • (c + t • v) + s • b := by
      dsimp only [c]
      module
    rwa [hid]

/-- For $2 \le m$, $0 < r$, and any finite set $F \subseteq \mathbb{R}^m$, the punctured open
Euclidean ball $B(x, r) \setminus F$ is path-connected. -/
theorem isPathConnected_ball_diff_finite (hm : 2 ≤ m)
    (x : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    {F : Set (EuclideanSpace ℝ (Fin m))} (hF : F.Finite) :
    IsPathConnected (Metric.ball x r \ F) :=
  Metric.isOpen_ball.isPathConnected_diff_finite hm (convex_ball x r)
    (Metric.nonempty_ball.mpr hr) hF

/-- For $2 \le m$, $0 < r$, and any finite set $F \subseteq \mathbb{R}^m$, the punctured open
Euclidean ball $B(x, r) \setminus F$ is connected. -/
theorem isConnected_ball_diff_finite (hm : 2 ≤ m)
    (x : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    {F : Set (EuclideanSpace ℝ (Fin m))} (hF : F.Finite) : IsConnected (Metric.ball x r \ F) :=
  (isPathConnected_ball_diff_finite hm x hr hF).isConnected

/-- For $2 \le m$, arbitrary radius $r \in \mathbb{R}$, and any finite set
$F \subseteq \mathbb{R}^m$, the punctured ball $B(x, r) \setminus F$ is preconnected. -/
theorem isPreconnected_ball_diff_finite (hm : 2 ≤ m)
    (x : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    {F : Set (EuclideanSpace ℝ (Fin m))} (hF : F.Finite) :
    IsPreconnected (Metric.ball x r \ F) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr, Set.empty_sdiff]
    exact isPreconnected_empty
  · exact (isConnected_ball_diff_finite hm x hr hF).isPreconnected

/-- For $2 \le m$ and $0 < r$, any single-point punctured open ball $B(x, r) \setminus \{p\}$ in
$\mathbb{R}^m$ is path-connected. -/
theorem isPathConnected_ball_diff_singleton (hm : 2 ≤ m)
    (x p : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball x r \ {p}) :=
  isPathConnected_ball_diff_finite hm x hr (Set.finite_singleton p)

/-- For $2 \le m$ and $0 < r$, any single-point punctured open ball $B(x, r) \setminus \{p\}$ in
$\mathbb{R}^m$ is connected. -/
theorem isConnected_ball_diff_singleton (hm : 2 ≤ m)
    (x p : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) : IsConnected (Metric.ball x r \ {p}) :=
  (isPathConnected_ball_diff_singleton hm x p hr).isConnected

/-- For $2 \le m$ and any finite set $F \subseteq \mathbb{R}^m$, the finitely punctured space
$\mathbb{R}^m \setminus F$ is path-connected. -/
theorem isPathConnected_univ_diff_finite (hm : 2 ≤ m)
    {F : Set (EuclideanSpace ℝ (Fin m))} (hF : F.Finite) : IsPathConnected (Set.univ \ F) :=
  isOpen_univ.isPathConnected_diff_finite hm convex_univ Set.univ_nonempty hF

/-- For $2 \le m$ and any finite set $F \subseteq \mathbb{R}^m$, the finitely punctured space
$\mathbb{R}^m \setminus F$ is connected. -/
theorem isConnected_univ_diff_finite (hm : 2 ≤ m)
    {F : Set (EuclideanSpace ℝ (Fin m))} (hF : F.Finite) : IsConnected (Set.univ \ F) :=
  (isPathConnected_univ_diff_finite hm hF).isConnected

/-- For $2 \le m$ and any point $p \in \mathbb{R}^m$, the punctured space $\{p\}^c$ is
path-connected. -/
theorem isPathConnected_compl_singleton_euclideanSpace (hm : 2 ≤ m)
    (p : EuclideanSpace ℝ (Fin m)) :
    IsPathConnected ({p}ᶜ : Set (EuclideanSpace ℝ (Fin m))) := by
  rw [Set.compl_eq_univ_sdiff]
  exact isPathConnected_univ_diff_finite hm (Set.finite_singleton p)

/-- For $2 \le m$ and any point $p \in \mathbb{R}^m$, the punctured space $\{p\}^c$ is connected. -/
theorem isConnected_compl_singleton_euclideanSpace (hm : 2 ≤ m)
    (p : EuclideanSpace ℝ (Fin m)) : IsConnected ({p}ᶜ : Set (EuclideanSpace ℝ (Fin m))) :=
  (isPathConnected_compl_singleton_euclideanSpace hm p).isConnected

end PuncturedEuclideanConnectedness

section PuncturedManifoldConnectedness

private lemma one_lt_rank_euclideanSpace_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin m)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < m)

private lemma puncture_open_separation_contradiction {M : Type*} [TopologicalSpace M] [T1Space M]
    {U B V₁ V₂ : Set M} {p : M} (hU_conn : IsConnected U) (hpU : p ∈ U) (hpB : p ∈ B)
    (hB_open : IsOpen B) (hBp_conn : IsConnected (B \ {p}))
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hcov : U \ {p} ⊆ V₁ ∪ V₂) (hBp_sub : B \ {p} ⊆ U \ {p})
    (hBp_hit₁ : ((B \ {p}) ∩ V₁).Nonempty) (hne₂ : ((U \ {p}) ∩ V₂).Nonempty)
    (hdisj : (U \ {p}) ∩ (V₁ ∩ V₂) = ∅) : False := by
  have hBp_disj_V₂ : (B \ {p}) ∩ V₂ = ∅ := by
    by_contra hne_B₂
    replace hne_B₂ := Set.ne_empty_iff_nonempty.mp hne_B₂
    obtain ⟨w, hw⟩ := hBp_conn.isPreconnected V₁ V₂ hV₁ hV₂ (hBp_sub.trans hcov) hBp_hit₁ hne_B₂
    have hwU : w ∈ (U \ {p}) ∩ (V₁ ∩ V₂) := ⟨hBp_sub hw.1, hw.2⟩
    rw [hdisj] at hwU
    exact hwU
  have hBp_sub_V₁ : B \ {p} ⊆ V₁ := fun z hz ↦ (hcov (hBp_sub hz)).resolve_right fun hz₂ ↦ by
    have hmem : z ∈ (B \ {p}) ∩ V₂ := ⟨hz, hz₂⟩
    rw [hBp_disj_V₂] at hmem
    exact hmem
  have hU_cov : U ⊆ (V₁ ∪ B) ∪ (V₂ \ {p}) := fun x hxU ↦ by
    by_cases hxp : x = p
    · exact Or.inl (Or.inr (hxp ▸ hpB))
    · exact (hcov ⟨hxU, hxp⟩).imp Or.inl fun hx₂ ↦ ⟨hx₂, hxp⟩
  obtain ⟨y, hyU, hyV₂⟩ := hne₂
  obtain ⟨z, hzU, hz₁, hz₂⟩ := hU_conn.isPreconnected (V₁ ∪ B) (V₂ \ {p})
    (hV₁.union hB_open) (hV₂.sdiff isClosed_singleton) hU_cov ⟨p, hpU, Or.inr hpB⟩
    ⟨y, hyU.1, hyV₂, hyU.2⟩
  have hz_inter : z ∈ (U \ {p}) ∩ (V₁ ∩ V₂) :=
    ⟨⟨hzU, hz₂.2⟩, hz₁.elim id fun hB ↦ hBp_sub_V₁ ⟨hB, hz₂.2⟩, hz₂.1⟩
  rw [hdisj] at hz_inter
  exact hz_inter

namespace ChartedSpace

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]

/-- Every point $x$ of a topological $m$-manifold $M$ ($2 \le m$) has arbitrarily small
neighbourhoods $V$ whose punctured versions $V \setminus \{x\}$ are connected. -/
theorem exists_mem_nhds_subset_isConnected_sdiff_singleton (hm : 2 ≤ m) {x : M} {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) :=
  TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source
    (one_lt_rank_euclideanSpace_of_two_le hm) (chartAt (EuclideanSpace ℝ (Fin m)) x)
    (mem_chart_source _ x) hU

/-- Removing a closed discrete subset from a preconnected topological $m$-manifold ($2 \le m$)
preserves preconnectedness. -/
theorem isPreconnected_compl_of_isDiscrete (hm : 2 ≤ m) [PreconnectedSpace M] {s : Set M}
    (hs_closed : IsClosed s) (hs_disc : IsDiscrete s) : IsPreconnected sᶜ :=
  TauCeti.isPreconnected_compl_of_isDiscrete hs_closed hs_disc fun _ _ _ hU ↦
    exists_mem_nhds_subset_isConnected_sdiff_singleton hm hU

/-- Removing a closed discrete subset from a connected topological $m$-manifold ($2 \le m$)
preserves connectedness. -/
theorem isConnected_compl_of_isDiscrete (hm : 2 ≤ m) [ConnectedSpace M] {s : Set M}
    (hs_closed : IsClosed s) (hs_disc : IsDiscrete s) : IsConnected sᶜ := by
  refine ⟨?_, isPreconnected_compl_of_isDiscrete hm hs_closed hs_disc⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  by_cases hxs : x ∈ s
  · obtain ⟨u, hu_open, hus⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hs_disc x hxs
    have hxu : x ∈ u := (hus.symm ▸ Set.mem_singleton x : x ∈ u ∩ s).1
    obtain ⟨V, _, hVu, hVc⟩ :=
      exists_mem_nhds_subset_isConnected_sdiff_singleton hm (hu_open.mem_nhds hxu)
    obtain ⟨y, hyV, hyx⟩ := hVc.nonempty
    refine ⟨y, fun hys ↦ hyx ?_⟩
    have hyus : y ∈ u ∩ s := ⟨hVu hyV, hys⟩
    rwa [hus, Set.mem_singleton_iff] at hyus
  · exact ⟨x, hxs⟩

/-- Removing a closed discrete subset from a connected topological $m$-manifold ($2 \le m$) yields
a path-connected complement. -/
theorem isPathConnected_compl_of_isDiscrete (hm : 2 ≤ m) [ConnectedSpace M] {s : Set M}
    (hs_closed : IsClosed s) (hs_disc : IsDiscrete s) : IsPathConnected sᶜ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m)) M
  exact hs_closed.isOpen_compl.isConnected_iff_isPathConnected.mp
    (isConnected_compl_of_isDiscrete hm hs_closed hs_disc)

/-- If $U \subseteq M$ is a connected open subset of a topological $m$-manifold $M$ ($2 \le m$),
then $U \setminus \{p\}$ is connected for every $p \in M$. -/
theorem isConnected_open_diff_singleton (hm : 2 ≤ m)
    {U : Set M} (hU_open : IsOpen U) (hU_conn : IsConnected U) (p : M) :
    IsConnected (U \ {p}) := by
  have : T1Space M := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin m)) M
  by_cases hp : p ∈ U
  · let e := chartAt (EuclideanSpace ℝ (Fin m)) p
    have hp_Ue : p ∈ U ∩ e.source := ⟨hp, mem_chart_source _ p⟩
    have himg_open : IsOpen (e '' (U ∩ e.source)) :=
      (e.isOpen_image_iff_of_subset_source Set.inter_subset_right).mpr (hU_open.inter e.open_source)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp himg_open (e p) ⟨p, hp_Ue, rfl⟩
    have hr_tgt : Metric.ball (e p) r ⊆ e.target := fun z hz ↦ by
      rcases hr_sub hz with ⟨w, hw, rfl⟩
      exact e.map_source hw.2
    let B : Set M := e.symm '' Metric.ball (e p) r
    have hB_open : IsOpen B :=
      (e.symm.isOpen_image_iff_of_subset_source hr_tgt).mpr Metric.isOpen_ball
    have hpB : p ∈ B := ⟨e p, Metric.mem_ball_self hr_pos, e.left_inv hp_Ue.2⟩
    have hB_sub_U : B ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      rcases hr_sub hz with ⟨w, hw, rfl⟩
      rw [e.left_inv hw.2]
      exact hw.1
    have hBp_eq : B \ {p} = e.symm '' (Metric.ball (e p) r \ {e p}) := by
      ext y
      refine ⟨fun ⟨⟨z, hz, hzy⟩, hyp⟩ ↦ ⟨z, ⟨hz, fun h ↦ hyp (hzy ▸ h ▸ e.left_inv hp_Ue.2)⟩, hzy⟩,
        fun ⟨z, ⟨hz, hzep⟩, hzy⟩ ↦ ⟨⟨z, hz, hzy⟩, fun hyp ↦ hzep ?_⟩⟩
      have heval := congrArg e (hzy.trans hyp)
      rwa [e.right_inv (hr_tgt hz)] at heval
    have hBp_conn : IsConnected (B \ {p}) := by
      rw [hBp_eq]
      exact (TauCeti.isConnected_ball_sdiff_singleton
        (one_lt_rank_euclideanSpace_of_two_le hm) (e p) hr_pos).image e.symm
        (e.continuousOn_symm.mono (Set.sdiff_subset.trans hr_tgt))
    have hBp_sub : B \ {p} ⊆ U \ {p} := Set.sdiff_subset_sdiff_left hB_sub_U
    refine ⟨hBp_conn.nonempty.mono hBp_sub, fun V₁ V₂ hV₁ hV₂ hcov hne₁ hne₂ ↦ ?_⟩
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    obtain ⟨q, hqBp⟩ := hBp_conn.nonempty
    rcases hcov (hBp_sub hqBp) with hq₁ | hq₂
    · exact puncture_open_separation_contradiction hU_conn hp hpB hB_open hBp_conn hV₁ hV₂
        hcov hBp_sub ⟨q, hqBp, hq₁⟩ hne₂ hnot
    · exact puncture_open_separation_contradiction hU_conn hp hpB hB_open hBp_conn hV₂ hV₁
        (fun x hx ↦ (hcov hx).symm) hBp_sub ⟨q, hqBp, hq₂⟩ hne₁ (by rwa [Set.inter_comm V₂ V₁])
  · rwa [Set.sdiff_singleton_eq_self hp]

/-- If $U \subseteq M$ is a connected open subset of a topological $m$-manifold $M$ ($2 \le m$),
then $U \setminus F$ is connected for every finite set $F \subseteq M$. -/
theorem isConnected_open_diff_finite (hm : 2 ≤ m)
    {U F : Set M} (hU_open : IsOpen U) (hU_conn : IsConnected U) (hF : F.Finite) :
    IsConnected (U \ F) := by
  have : T1Space M := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin m)) M
  refine Set.Finite.induction_on F hF (by rwa [Set.sdiff_empty]) fun {a s} _ hs_fin ih ↦ ?_
  have heq : U \ insert a s = (U \ s) \ {a} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [heq]
  exact isConnected_open_diff_singleton hm (hU_open.sdiff hs_fin.isClosed) ih a

/-- If $U \subseteq M$ is a connected open subset of a topological $m$-manifold $M$ ($2 \le m$),
then $U \setminus F$ is path-connected for every finite set $F \subseteq M$. -/
theorem isPathConnected_open_diff_finite (hm : 2 ≤ m)
    {U F : Set M} (hU_open : IsOpen U) (hU_conn : IsConnected U) (hF : F.Finite) :
    IsPathConnected (U \ F) := by
  have : T1Space M := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin m)) M
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m)) M
  exact (hU_open.sdiff hF.isClosed).isConnected_iff_isPathConnected.mp
    (isConnected_open_diff_finite hm hU_open hU_conn hF)

/-- If $U \subseteq M$ is a connected open subset of a topological $m$-manifold $M$ ($2 \le m$),
then $U \setminus \{p\}$ is path-connected for every $p \in M$. -/
theorem isPathConnected_open_diff_singleton (hm : 2 ≤ m)
    {U : Set M} (hU_open : IsOpen U) (hU_conn : IsConnected U) (p : M) :
    IsPathConnected (U \ {p}) :=
  isPathConnected_open_diff_finite hm hU_open hU_conn (Set.finite_singleton p)

/-- For any connected topological $m$-manifold $M$ ($2 \le m$) and any finite set $F \subseteq M$,
the punctured manifold `Set.univ \ F` is connected. -/
theorem isConnected_univ_diff_finite (hm : 2 ≤ m) [ConnectedSpace M]
    {F : Set M} (hF : F.Finite) : IsConnected (Set.univ \ F) :=
  isConnected_open_diff_finite hm isOpen_univ isConnected_univ hF

/-- For any connected topological $m$-manifold $M$ ($2 \le m$) and any finite set $F \subseteq M$,
the punctured manifold `Set.univ \ F` is path-connected. -/
theorem isPathConnected_univ_diff_finite (hm : 2 ≤ m) [ConnectedSpace M]
    {F : Set M} (hF : F.Finite) : IsPathConnected (Set.univ \ F) :=
  isPathConnected_open_diff_finite hm isOpen_univ isConnected_univ hF

/-- For any connected topological $m$-manifold $M$ ($2 \le m$) and any finite set $F \subseteq M$,
the punctured subtype `↥(Set.univ \ F)` is a `ConnectedSpace`. -/
theorem connectedSpace_subtype_univ_diff_finite (hm : 2 ≤ m) [ConnectedSpace M]
    {F : Set M} (hF : F.Finite) : ConnectedSpace ↥(Set.univ \ F) :=
  isConnected_iff_connectedSpace.mp (isConnected_univ_diff_finite hm hF)

/-- For any connected topological $m$-manifold $M$ ($2 \le m$) and any point $p \in M$, the
singleton complement `{p}ᶜ` is connected. -/
theorem isConnected_compl_singleton (hm : 2 ≤ m) [ConnectedSpace M] (p : M) :
    IsConnected ({p}ᶜ : Set M) := by
  rw [Set.compl_eq_univ_sdiff]
  exact isConnected_univ_diff_finite hm (Set.finite_singleton p)

/-- For any connected topological $m$-manifold $M$ ($2 \le m$) and any point $p \in M$, the
singleton complement `{p}ᶜ` is path-connected. -/
theorem isPathConnected_compl_singleton (hm : 2 ≤ m) [ConnectedSpace M] (p : M) :
    IsPathConnected ({p}ᶜ : Set M) := by
  rw [Set.compl_eq_univ_sdiff]
  exact isPathConnected_univ_diff_finite hm (Set.finite_singleton p)

/-- For any connected topological $m$-manifold $M$ ($2 \le m$) and any point $p \in M$, the
punctured subtype `↥({p}ᶜ)` is a `ConnectedSpace`. -/
theorem connectedSpace_compl_singleton (hm : 2 ≤ m) [ConnectedSpace M] (p : M) :
    ConnectedSpace ↥({p}ᶜ : Set M) :=
  isConnected_iff_connectedSpace.mp (isConnected_compl_singleton hm p)

end ChartedSpace

end PuncturedManifoldConnectedness

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` witness for a doubly punctured open ball in $\mathbb{R}^2$. -/
theorem nontrivial_ball_diff_pair_euclideanTwo :
    Nontrivial ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \
      {0, PiLp.single 2 (0 : Fin 2) 1}) := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1 : Fin 2) (1 / 2)
  let p₂ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1 : Fin 2) 1
  have hp₁_ball : p₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hp₂_ball : p₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    norm_num
  have hp₁_not : p₁ ∉ ({0, PiLp.single 2 (0 : Fin 2) 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro (h | h) <;>
    · have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
      simp only [p₁, PiLp.zero_apply, PiLp.single_apply, ↓reduceIte, one_ne_zero] at hc
      norm_num at hc
  have hp₂_not : p₂ ∉ ({0, PiLp.single 2 (0 : Fin 2) 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro (h | h) <;>
    · have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
      simp only [p₂, PiLp.zero_apply, PiLp.single_apply, ↓reduceIte, one_ne_zero] at hc
  refine ⟨⟨p₁, hp₁_ball, hp₁_not⟩, ⟨p₂, hp₂_ball, hp₂_not⟩, fun heq ↦ ?_⟩
  have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (congrArg Subtype.val heq)
  simp only [p₁, p₂, PiLp.single_apply, ↓reduceIte] at hc
  norm_num at hc

/-- Concrete two-dimensional witness for finitely punctured ball connectedness: removing two
distinct points from the radius-$2$ open ball in $\mathbb{R}^2$ leaves a path-connected set. -/
theorem isPathConnected_ball_diff_pair_euclideanTwo :
    IsPathConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \
      {0, PiLp.single 2 (0 : Fin 2) 1}) :=
  isPathConnected_ball_diff_finite (by omega) 0 zero_lt_two ((Set.finite_singleton _).insert _)

/-- Sharpness witness for the dimension bound $2 \le m$ in punctured connectedness: in dimension
$m = 1$, removing the origin disconnects $\mathbb{R}^1$. -/
theorem not_isConnected_compl_singleton_euclideanOne :
    ¬ IsConnected ({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro hconn
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x : EuclideanSpace ℝ (Fin 1) | x 0 < 0}
  let V : Set (EuclideanSpace ℝ (Fin 1)) := {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}
  have hU : IsOpen U := isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hcov : ({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) ⊆ U ∪ V := by
    intro x hx
    rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact False.elim (hx (by ext i; fin_cases i; exact heq))
    · exact Or.inr hgt
  let m1 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 0 (-1)
  let p1 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 0 1
  have hm1 : m1 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    simp only [m1, PiLp.single_apply, ↓reduceIte, PiLp.zero_apply] at hc
    linarith
  have hp1 : p1 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    simp only [p1, PiLp.single_apply, ↓reduceIte, PiLp.zero_apply] at hc
    linarith
  obtain ⟨z, _, hzU, hzV⟩ := hconn.isPreconnected U V hU hV hcov
    ⟨m1, hm1, by simp [U, m1]⟩
    ⟨p1, hp1, by simp [V, p1]⟩
  simp only [U, V, Set.mem_ofPred] at hzU hzV
  exact lt_asymm hzU hzV

end NontrivialWitnesses
