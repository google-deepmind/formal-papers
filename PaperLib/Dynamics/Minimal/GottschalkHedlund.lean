module

public import PaperLib.Dynamics.Minimal.Equicontinuous.Witnesses
public import PaperLib.Dynamics.Minimal.Gottschalk
public import Mathlib.Dynamics.BirkhoffSum.Basic

/-!
# Equivariant and Discrete-Time Topological Gottschalk–Hedlund Theorems

This module establishes the topological Gottschalk–Hedlund coboundary criterion for both arbitrary
minimal group actions (`MulAction.IsContinuousCocycle`) and single minimal homeomorphisms
(`Homeomorph.IsMinimalHomeo`) on compact Hausdorff spaces:

1. **Equivariant Gottschalk–Hedlund (`MulAction.IsContinuousCocycle`)**: continuous additive
   cocycles $c : \Gamma \to M \to \mathbb{R}$, skew-product dynamics on $M \times \mathbb{R}$,
   vertical translations, Zorn minimal compact skew-invariant sets, vertical fiber uniqueness, and
   the equivalence between orbitwise cocycle boundedness at a single point and continuous
   coboundary trivialization $c(g, x) = \varphi(x) - \varphi(g \cdot x)$.
2. **Discrete-Time Topological Gottschalk–Hedlund (`Homeomorph`)**: minimal homeomorphisms,
   density of forward $\mathbb{N}$-orbits on compact spaces via Gottschalk's syndetic return-time
   theorem, two-sided integer Birkhoff sums (`Homeomorph.zBirkhoffSum`) as continuous
   $\mathbb{Z}$-cocycles, and the equivalence between one-sided forward Birkhoff-sum boundedness at
   a single point and continuous coboundary equations $\varphi(x) = \psi(f(x)) - \psi(x)$ and
   $\varphi(x) = \psi(x) - \psi(f(x))$.
3. **Non-Vacuity and Sharpness Witnesses**: positive and negative cocycle, skew-invariant
   compactness, minimal homeomorphism, active irrational-rotation coboundary, and constant-`1`
   unboundedness witnesses on `UnitAddCircle` and `ℤ`.

## Main declarations

- `MulAction.IsContinuousCocycle`, `MulAction.isContinuousCocycle_def`,
  `MulAction.isContinuousCocycle_iff`, `MulAction.IsContinuousCocycle.zero`,
  `MulAction.IsContinuousCocycle.not_const_one`, `MulAction.IsContinuousCocycle.of_coboundary`,
  `MulAction.IsContinuousCocycle.map_one`, `MulAction.IsContinuousCocycle.map_inv_smul`,
  `MulAction.IsContinuousCocycle.map_inv`, `MulAction.IsContinuousCocycle.skewAct`,
  `MulAction.IsContinuousCocycle.vertTrans`, `MulAction.IsContinuousCocycle.IsSkewInvariantCompact`,
  `MulAction.IsContinuousCocycle.exists_minimal_isSkewInvariantCompact`,
  `MulAction.IsContinuousCocycle.snd_unique_of_minimal_isSkewInvariantCompact`,
  `MulAction.IsContinuousCocycle.minimalFstHomeomorph`,
  `MulAction.IsContinuousCocycle.bddAbove_of_exists_continuous_eq_sub`,
  `MulAction.IsContinuousCocycle.exists_continuous_eq_sub_of_bddAbove`,
  `MulAction.IsContinuousCocycle.bddAbove_iff_exists_continuous_eq_sub`,
  `MulAction.IsContinuousCocycle.exists_bddAbove_iff_exists_continuous_eq_sub`.
- `Homeomorph.IsMinimalHomeo`, `Homeomorph.IsMinimalHomeo.dense_range_iterate`,
  `Homeomorph.IsMinimalHomeo.dense_range_pow`, `Homeomorph.zBirkhoffSum`,
  `Homeomorph.exists_continuous_eq_sub_of_bddAbove_birkhoffSum`,
  `Homeomorph.exists_continuous_eq_sub_apply_of_bddAbove_birkhoffSum`,
  `Homeomorph.bddAbove_birkhoffSum_iff_exists_continuous_eq_sub`,
  `Homeomorph.exists_bddAbove_birkhoffSum_iff_exists_continuous_eq_sub`,
  `Homeomorph.bddAbove_birkhoffSum_iff_exists_continuous_eq_sub_apply`.
- `MulAction.IsContinuousCocycle.exists_nontrivial_bounded_unitAddCircle`,
  `MulAction.IsContinuousCocycle.not_isContinuousCocycle_const_one_unitAddCircle`,
  `MulAction.IsContinuousCocycle.exists_unbounded_int`,
  `MulAction.IsContinuousCocycle.isSkewInvariantCompact_witnesses_unitAddCircle`,
  `Homeomorph.isMinimalHomeo_circleRot`, `Homeomorph.not_isMinimalHomeo_refl_unitAddCircle`,
  `Homeomorph.exists_nontrivial_minimal_coboundary_unitAddCircle`,
  `Homeomorph.not_bddAbove_birkhoffSum_const_one_circleRot`.

## References

* Przemysław Berk, Frank Trujillo, *Rigidity for piece-wise smooth circle maps and certain
  GIETs*, arXiv:2210.14886 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

/-! ### Section 1: Continuous Additive Cocycles and Equivariant Gottschalk–Hedlund -/

namespace MulAction

/-- A continuous additive cocycle $c : \Gamma \to M \to \mathbb{R}$ for a left action of $\Gamma$
on a topological space $M$: $x \mapsto c(g, x)$ is continuous for each $g \in \Gamma$ and
$c(f g, x) = c(g, x) + c(f, g \cdot x)$ for all $f, g \in \Gamma$ and $x \in M$. -/
structure IsContinuousCocycle (Γ : Type*) [Mul Γ] {M : Type*} [TopologicalSpace M] [SMul Γ M]
    (c : Γ → M → ℝ) : Prop where
  /-- For each $g \in \Gamma$, the spatial profile $x \mapsto c(g, x)$ is continuous. -/
  continuous_apply : ∀ g : Γ, Continuous (c g)
  /-- The additive cocycle identity $c(f g, x) = c(g, x) + c(f, g \cdot x)$. -/
  cocycle : ∀ (f g : Γ) (x : M), c (f * g) x = c g x + c f (g • x)

@[simp, grind =]
lemma isContinuousCocycle_iff (Γ : Type*) [Mul Γ] {M : Type*} [TopologicalSpace M] [SMul Γ M]
    (c : Γ → M → ℝ) :
    IsContinuousCocycle Γ c ↔
      (∀ g : Γ, Continuous (c g)) ∧ ∀ (f g : Γ) (x : M), c (f * g) x = c g x + c f (g • x) :=
  ⟨fun h ↦ ⟨h.continuous_apply, h.cocycle⟩, fun h ↦ ⟨h.1, h.2⟩⟩

lemma isContinuousCocycle_def (Γ : Type*) [Mul Γ] {M : Type*} [TopologicalSpace M] [SMul Γ M]
    (c : Γ → M → ℝ) :
    IsContinuousCocycle Γ c =
      ((∀ g : Γ, Continuous (c g)) ∧ ∀ (f g : Γ) (x : M), c (f * g) x = c g x + c f (g • x)) :=
  propext (isContinuousCocycle_iff Γ c)

namespace IsContinuousCocycle

section Basic

variable {Γ M : Type*}

/-- The identically zero map is a continuous additive cocycle. -/
theorem zero [Mul Γ] [TopologicalSpace M] [SMul Γ M] :
    IsContinuousCocycle Γ (fun _ (_ : M) ↦ (0 : ℝ)) where
  continuous_apply _ := continuous_const
  cocycle _ _ _ := by simp

/-- On nonempty types, the constant map `1` is not a continuous additive cocycle. -/
theorem not_const_one [Mul Γ] [Nonempty Γ] [TopologicalSpace M] [SMul Γ M] [Nonempty M] :
    ¬ IsContinuousCocycle Γ (fun _ (_ : M) ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨g⟩ := ‹Nonempty Γ›; obtain ⟨x⟩ := ‹Nonempty M›
  have h1 := h.cocycle g g x
  norm_num at h1

/-- Any continuous coboundary $(g, x) \mapsto \varphi(x) - \varphi(g \cdot x)$ is a continuous
additive cocycle. -/
theorem of_coboundary [Monoid Γ] [TopologicalSpace M] [MulAction Γ M] [ContinuousConstSMul Γ M]
    {φ : M → ℝ} (hφ : Continuous φ) :
    IsContinuousCocycle Γ (fun g x ↦ φ x - φ (g • x)) where
  continuous_apply g := hφ.sub (hφ.comp (continuous_const_smul g))
  cocycle f g x := by rw [mul_smul]; ring

/-- Skew-product action $(g, (x, t)) \mapsto (g \cdot x, t - c(g, x))$ on $M \times \mathbb{R}$. -/
def skewAct [SMul Γ M] (c : Γ → M → ℝ) (g : Γ) (p : M × ℝ) : M × ℝ := (g • p.1, p.2 - c g p.1)

lemma skewAct_def [SMul Γ M] (c : Γ → M → ℝ) (g : Γ) (p : M × ℝ) :
    skewAct c g p = (g • p.1, p.2 - c g p.1) := rfl

@[simp, grind =]
lemma skewAct_fst [SMul Γ M] (c : Γ → M → ℝ) (g : Γ) (p : M × ℝ) :
    (skewAct c g p).1 = g • p.1 := rfl

@[simp, grind =]
lemma skewAct_snd [SMul Γ M] (c : Γ → M → ℝ) (g : Γ) (p : M × ℝ) :
    (skewAct c g p).2 = p.2 - c g p.1 := rfl

/-- Vertical translation $(x, s) \mapsto (x, s + t)$ on $M \times \mathbb{R}$. -/
def vertTrans (t : ℝ) (p : M × ℝ) : M × ℝ := (p.1, p.2 + t)

lemma vertTrans_def (t : ℝ) (p : M × ℝ) : vertTrans t p = (p.1, p.2 + t) := rfl

@[simp, grind =]
lemma vertTrans_fst (t : ℝ) (p : M × ℝ) : (vertTrans t p).1 = p.1 := rfl

@[simp, grind =]
lemma vertTrans_snd (t : ℝ) (p : M × ℝ) : (vertTrans t p).2 = p.2 + t := rfl

@[simp]
lemma vertTrans_zero (p : M × ℝ) : vertTrans 0 p = p := by ext <;> simp [vertTrans_def]

@[simp]
lemma vertTrans_neg_vertTrans (t : ℝ) (p : M × ℝ) : vertTrans (-t) (vertTrans t p) = p := by
  ext <;> simp [vertTrans_def]

/-- Vertical translations commute with `skewAct`. -/
theorem skewAct_vertTrans [SMul Γ M] (c : Γ → M → ℝ) (g : Γ) (t : ℝ) (p : M × ℝ) :
    skewAct c g (vertTrans t p) = vertTrans t (skewAct c g p) := by
  ext
  · rfl
  · simp only [skewAct_snd, vertTrans_snd, vertTrans_fst]; ring

/-- Vertical translation is continuous on $M \times \mathbb{R}$. -/
theorem continuous_vertTrans [TopologicalSpace M] (t : ℝ) : Continuous (vertTrans (M := M) t) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

/-- On a compact space $M$, any continuous coboundary $c(g, x) = \varphi(x) - \varphi(g \cdot x)$
has bounded values $\{|c(g, x_0)| : g \in \Gamma\}$ at every point $x_0 \in M$. -/
theorem bddAbove_of_exists_continuous_eq_sub [SMul Γ M] [TopologicalSpace M] [CompactSpace M]
    {c : Γ → M → ℝ}
    (h : ∃ φ : M → ℝ, Continuous φ ∧ ∀ (g : Γ) (x : M), c g x = φ x - φ (g • x)) (x₀ : M) :
    BddAbove (range fun g : Γ ↦ |c g x₀|) := by
  rcases h with ⟨φ, hφ, hcob⟩
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_norm.comp hφ)).bddAbove
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨g, rfl⟩
  dsimp only
  rw [hcob g x₀]
  calc |φ x₀ - φ (g • x₀)| ≤ |φ x₀| + |φ (g • x₀)| := abs_sub _ _
    _ ≤ C + C := add_le_add (hC ⟨x₀, rfl⟩) (hC ⟨g • x₀, rfl⟩)
    _ = 2 * C := by ring

end Basic

section GroupAction

variable {Γ M : Type*} [Group Γ] [MulAction Γ M] [TopologicalSpace M] {c : Γ → M → ℝ}

/-- A continuous cocycle for a group action vanishes at the identity element $1 \in \Gamma$. -/
theorem map_one (hc : IsContinuousCocycle Γ c) (x : M) : c 1 x = 0 := by
  have h := hc.cocycle 1 1 x; rw [mul_one, one_smul] at h; linarith

/-- Cocycle identity for the inverse evaluated on $g \cdot x$: $c(g^{-1}, g \cdot x) = -c(g, x)$. -/
theorem map_inv_smul (hc : IsContinuousCocycle Γ c) (g : Γ) (x : M) :
    c g⁻¹ (g • x) = -c g x := by
  have h := hc.cocycle g⁻¹ g x; rw [inv_mul_cancel, hc.map_one] at h; linarith

/-- Cocycle identity for the inverse: $c(g^{-1}, x) = -c(g, g^{-1} \cdot x)$. -/
theorem map_inv (hc : IsContinuousCocycle Γ c) (g : Γ) (x : M) :
    c g⁻¹ x = -c g (g⁻¹ • x) := by
  have h := hc.map_inv_smul g (g⁻¹ • x); rwa [smul_inv_smul] at h

/-- `skewAct c 1` is the identity on $M \times \mathbb{R}$. -/
theorem skewAct_one (hc : IsContinuousCocycle Γ c) (p : M × ℝ) : skewAct c 1 p = p := by
  ext
  · exact one_smul Γ p.1
  · simp [hc.map_one]

/-- `skewAct` satisfies the group action law `skewAct c (f * g) p = skewAct c f (skewAct c g p)`. -/
theorem skewAct_mul (hc : IsContinuousCocycle Γ c) (f g : Γ) (p : M × ℝ) :
    skewAct c (f * g) p = skewAct c f (skewAct c g p) := by
  ext
  · exact mul_smul f g p.1
  · simp only [skewAct_snd, skewAct_fst, hc.cocycle]; ring

/-- For each $g \in \Gamma$, `skewAct c g` is continuous on $M \times \mathbb{R}$. -/
theorem continuous_skewAct [ContinuousConstSMul Γ M] (hc : IsContinuousCocycle Γ c) (g : Γ) :
    Continuous (skewAct c g) :=
  (continuous_fst.const_smul g).prodMk
    (continuous_snd.sub ((hc.continuous_apply g).comp continuous_fst))

/-- A subset $K \subseteq M \times \mathbb{R}$ is nonempty, compact, and invariant under
`skewAct c g` for every $g \in \Gamma$. -/
def IsSkewInvariantCompact (c : Γ → M → ℝ) (K : Set (M × ℝ)) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ ∀ g : Γ, MapsTo (skewAct c g) K K

lemma isSkewInvariantCompact_def (c : Γ → M → ℝ) (K : Set (M × ℝ)) :
    IsSkewInvariantCompact c K =
      (K.Nonempty ∧ IsCompact K ∧ ∀ g : Γ, MapsTo (skewAct c g) K K) := rfl

@[simp, grind =]
lemma isSkewInvariantCompact_iff (c : Γ → M → ℝ) (K : Set (M × ℝ)) :
    IsSkewInvariantCompact c K ↔
      K.Nonempty ∧ IsCompact K ∧ ∀ g : Γ, MapsTo (skewAct c g) K K := Iff.rfl

/-- The empty set does not satisfy `IsSkewInvariantCompact`. -/
theorem not_isSkewInvariantCompact_empty (c : Γ → M → ℝ) : ¬ IsSkewInvariantCompact c ∅ :=
  fun h ↦ h.1.ne_empty rfl

/-- Vertical translation preserves `IsSkewInvariantCompact`. -/
theorem IsSkewInvariantCompact.image_vertTrans {K : Set (M × ℝ)}
    (hK : IsSkewInvariantCompact c K) (t : ℝ) : IsSkewInvariantCompact c (vertTrans t '' K) := by
  refine ⟨hK.1.image _, hK.2.1.image (continuous_vertTrans t), fun g ↦ ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [skewAct_vertTrans]
  exact ⟨skewAct c g p, hK.2.2 g hp, rfl⟩

/-- If $|c(g, x_0)|$ is bounded above over $g \in \Gamma$ on a compact space $M$, the closure of
the skew-product orbit of $(x_0, 0)$ is a nonempty compact skew-invariant set. -/
theorem isSkewInvariantCompact_closure_orbit [CompactSpace M] [ContinuousConstSMul Γ M]
    (hc : IsContinuousCocycle Γ c) {x₀ : M}
    (hbdd : BddAbove (range fun g : Γ ↦ |c g x₀|)) :
    IsSkewInvariantCompact c (closure (range fun g : Γ ↦ skewAct c g (x₀, 0))) := by
  obtain ⟨B, hB⟩ := hbdd
  let O : Set (M × ℝ) := range fun g : Γ ↦ skewAct c g (x₀, 0)
  have hO_sub : O ⊆ univ ×ˢ Icc (-B) B := by
    rintro _ ⟨g, rfl⟩
    have hg : |c g x₀| ≤ B := hB ⟨g, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    simp only [skewAct_snd, zero_sub, mem_Icc, neg_le_neg_iff]
    exact ⟨(abs_le.mp hg).2, neg_le.mp (abs_le.mp hg).1⟩
  have hcl_compact : IsCompact (closure O) :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hO_sub (isClosed_univ.prod isClosed_Icc))
  refine ⟨Set.Nonempty.closure ⟨skewAct c 1 (x₀, 0), 1, rfl⟩, hcl_compact, fun g ↦ ?_⟩
  exact Set.MapsTo.closure (fun _ ⟨h, hx⟩ ↦ hx ▸ ⟨g * h, by dsimp; rw [hc.skewAct_mul]⟩)
    (hc.continuous_skewAct g)

/-- Existence of a minimal nonempty compact skew-invariant subset via Zorn's Lemma. -/
theorem exists_minimal_isSkewInvariantCompact [CompactSpace M] [T2Space M]
    [ContinuousConstSMul Γ M] (hc : IsContinuousCocycle Γ c) {x₀ : M}
    (hbdd : BddAbove (range fun g : Γ ↦ |c g x₀|)) :
    ∃ K : Set (M × ℝ), Minimal (IsSkewInvariantCompact c) K := by
  obtain ⟨K, _, hK⟩ := zorn_superset_nonempty {S | IsSkewInvariantCompact c S}
    (fun C hCS hchain ⟨K₀, hK₀⟩ ↦ by
      have hsInter_compact : IsCompact (⋂₀ C) :=
        (hCS hK₀).2.1.of_isClosed_subset (isClosed_sInter fun S hS ↦ (hCS hS).2.1.isClosed)
          (sInter_subset_of_mem hK₀)
      have hsInter_ne : (⋂₀ C).Nonempty := by
        rw [sInter_eq_iInter]
        have : Nonempty C := ⟨⟨K₀, hK₀⟩⟩
        exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          ((↑) : C → Set (M × ℝ)) (DirectedOn.directed_val (IsChain.directedOn hchain.symm))
          (fun i ↦ (hCS i.property).1) (fun i ↦ (hCS i.property).2.1) (fun i ↦
              (hCS i.property).2.1.isClosed)
      exact ⟨⋂₀ C, ⟨hsInter_ne, hsInter_compact, fun g p hp ↦
        mem_sInter.mpr fun S hS ↦ (hCS hS).2.2 g (mem_sInter.mp hp S hS)⟩,
        fun S hS ↦ sInter_subset_of_mem hS⟩)
    _ (hc.isSkewInvariantCompact_closure_orbit hbdd)
  exact ⟨K, hK⟩

/-- For any nonempty compact skew-invariant subset $K \subseteq M \times \mathbb{R}$ over a
minimal action on a Hausdorff space $M$, the projection to the first coordinate is surjective. -/
theorem fst_image_eq_univ_of_isSkewInvariantCompact [T2Space M] [MulAction.IsMinimal Γ M]
    {K : Set (M × ℝ)} (hK : IsSkewInvariantCompact c K) : Prod.fst '' K = univ := by
  obtain ⟨⟨x₁, s₁⟩, hp₁⟩ := hK.1
  have horbit : MulAction.orbit Γ x₁ ⊆ Prod.fst '' K := fun _ ⟨g, hg⟩ ↦
    hg ▸ ⟨skewAct c g (x₁, s₁), hK.2.2 g hp₁, rfl⟩
  have hcl : closure (MulAction.orbit Γ x₁) ⊆ Prod.fst '' K :=
    (hK.2.1.image continuous_fst).isClosed.closure_subset_iff.mpr horbit
  rw [(MulAction.IsMinimal.dense_orbit x₁).closure_eq] at hcl
  exact top_unique hcl

private lemma sub_mem_of_minimal_isSkewInvariantCompact [T2Space M]
    {K : Set (M × ℝ)} (hK : Minimal (IsSkewInvariantCompact c) K)
    {x : M} {s₁ s₂ : ℝ} (h₁ : (x, s₁) ∈ K) (h₂ : (x, s₂) ∈ K) {p : M × ℝ} (hp : p ∈ K) :
    (p.1, p.2 - (s₂ - s₁)) ∈ K := by
  let t : ℝ := s₂ - s₁
  have htK := hK.prop.image_vertTrans t
  have hinter_K : IsSkewInvariantCompact c (K ∩ vertTrans t '' K) :=
    ⟨⟨(x, s₂), h₂, (x, s₁), h₁, by ext <;> simp [vertTrans_def, t]⟩,
      hK.prop.2.1.inter_right htK.2.1.isClosed,
      fun g q hq ↦ ⟨hK.prop.2.2 g hq.1, htK.2.2 g hq.2⟩⟩
  rcases ((hK.eq_of_subset hinter_K inter_subset_left).symm ▸ hp).2 with ⟨q, hqK, rfl⟩
  rwa [show ((vertTrans t q).1, (vertTrans t q).2 - (s₂ - s₁)) = q by
    ext <;> simp [vertTrans_def, t]]

/-- Vertical fiber uniqueness for a minimal nonempty compact skew-invariant subset $K$: above each
$x \in M$, there is at most one $s \in \mathbb{R}$ with $(x, s) \in K$. -/
theorem snd_unique_of_minimal_isSkewInvariantCompact [T2Space M]
    {K : Set (M × ℝ)} (hK : Minimal (IsSkewInvariantCompact c) K)
    {x : M} {s₁ s₂ : ℝ} (h₁ : (x, s₁) ∈ K) (h₂ : (x, s₂) ∈ K) : s₁ = s₂ := by
  obtain ⟨_, ⟨p₀, hp₀K, rfl⟩, hm_max⟩ :=
    (hK.prop.2.1.image continuous_snd).exists_isMaxOn (hK.prop.1.image Prod.snd)
      continuous_id.continuousOn
  have hle₁ : p₀.2 - (s₂ - s₁) ≤ p₀.2 :=
    hm_max ⟨_, sub_mem_of_minimal_isSkewInvariantCompact hK h₁ h₂ hp₀K, rfl⟩
  have hle₂ : p₀.2 - (s₁ - s₂) ≤ p₀.2 :=
    hm_max ⟨_, sub_mem_of_minimal_isSkewInvariantCompact hK h₂ h₁ hp₀K, rfl⟩
  linarith

/-- For a minimal nonempty compact skew-invariant subset $K \subseteq M \times \mathbb{R}$ over a
minimal action on a Hausdorff space $M$, the first-coordinate projection restricts to a
homeomorphism $K \simeq_t M$. -/
noncomputable def minimalFstHomeomorph [T2Space M] [MulAction.IsMinimal Γ M]
    {K : Set (M × ℝ)} (hK : Minimal (IsSkewInvariantCompact c) K) : K ≃ₜ M := by
  have hfst_univ : Prod.fst '' K = univ := fst_image_eq_univ_of_isSkewInvariantCompact hK.prop
  have hproj_bij : Bijective (fun p : K ↦ p.val.1) := by
    refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
    · dsimp only at hpq
      exact Subtype.ext (Prod.ext hpq
        (snd_unique_of_minimal_isSkewInvariantCompact hK (hpq ▸ p.property) q.property))
    · obtain ⟨p, hpK, rfl⟩ : ∃ p ∈ K, p.1 = x := by simpa using hfst_univ.ge (mem_univ x)
      exact ⟨⟨p, hpK⟩, rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.prop.2.1
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (fun p : K ↦ p.val.1) hproj_bij)
    (continuous_fst.comp continuous_subtypeVal)

@[simp, grind =]
lemma minimalFstHomeomorph_apply [T2Space M] [MulAction.IsMinimal Γ M]
    {K : Set (M × ℝ)} (hK : Minimal (IsSkewInvariantCompact c) K) (p : K) :
    minimalFstHomeomorph hK p = p.val.1 := rfl

lemma minimalFstHomeomorph_symm_fst [T2Space M] [MulAction.IsMinimal Γ M]
    {K : Set (M × ℝ)} (hK : Minimal (IsSkewInvariantCompact c) K) (x : M) :
    ((minimalFstHomeomorph hK).symm x).val.1 = x :=
  (minimalFstHomeomorph hK).apply_symm_apply x

/-- **Equivariant Gottschalk–Hedlund Theorem** (sufficient direction): for a minimal pointwise
continuous action of a group $\Gamma$ on a compact Hausdorff space $M$, boundedness of
$\{|c(g, x_0)| : g \in \Gamma\}$ at a point $x_0 \in M$ yields a continuous $\varphi : M \to
\mathbb{R}$ with $c(g, x) = \varphi(x) - \varphi(g \cdot x)$. -/
theorem exists_continuous_eq_sub_of_bddAbove [CompactSpace M] [T2Space M]
    [ContinuousConstSMul Γ M] [MulAction.IsMinimal Γ M]
    (hc : IsContinuousCocycle Γ c) {x₀ : M}
    (hbdd : BddAbove (range fun g : Γ ↦ |c g x₀|)) :
    ∃ φ : M → ℝ, Continuous φ ∧ ∀ (g : Γ) (x : M), c g x = φ x - φ (g • x) := by
  obtain ⟨K, hK⟩ := hc.exists_minimal_isSkewInvariantCompact hbdd
  let e : K ≃ₜ M := minimalFstHomeomorph hK
  let φ : M → ℝ := fun x ↦ (e.symm x).val.2
  have hmem_K : ∀ x : M, (x, φ x) ∈ K := fun x ↦ by
    have hx : ((e.symm x).val.1, φ x) ∈ K := (e.symm x).property
    rwa [minimalFstHomeomorph_symm_fst hK x] at hx
  refine ⟨φ, continuous_snd.comp (continuous_subtypeVal.comp e.symm.continuous), fun g x ↦ ?_⟩
  have heq : φ x - c g x = φ (g • x) :=
    snd_unique_of_minimal_isSkewInvariantCompact hK (hK.prop.2.2 g (hmem_K x)) (hmem_K (g • x))
  linarith

/-- **Pointwise Equivariant Gottschalk–Hedlund Equivalence**: at any $x_0 \in M$, boundedness of
$\{|c(g, x_0)| : g \in \Gamma\}$ is equivalent to $c$ being a continuous coboundary. -/
theorem bddAbove_iff_exists_continuous_eq_sub [CompactSpace M] [T2Space M]
    [ContinuousConstSMul Γ M] [MulAction.IsMinimal Γ M]
    (hc : IsContinuousCocycle Γ c) (x₀ : M) :
    BddAbove (range fun g : Γ ↦ |c g x₀|) ↔
      ∃ φ : M → ℝ, Continuous φ ∧ ∀ (g : Γ) (x : M), c g x = φ x - φ (g • x) :=
  ⟨hc.exists_continuous_eq_sub_of_bddAbove, fun h ↦ bddAbove_of_exists_continuous_eq_sub h x₀⟩

/-- **Equivariant Gottschalk–Hedlund Theorem**: on a nonempty compact Hausdorff space $M$,
boundedness of $\{|c(g, x_0)| : g \in \Gamma\}$ at some $x_0 \in M$ is equivalent to $c$ being a
continuous coboundary. -/
theorem exists_bddAbove_iff_exists_continuous_eq_sub [Nonempty M] [CompactSpace M] [T2Space M]
    [ContinuousConstSMul Γ M] [MulAction.IsMinimal Γ M]
    (hc : IsContinuousCocycle Γ c) :
    (∃ x₀ : M, BddAbove (range fun g : Γ ↦ |c g x₀|)) ↔
      ∃ φ : M → ℝ, Continuous φ ∧ ∀ (g : Γ) (x : M), c g x = φ x - φ (g • x) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  exact ⟨fun ⟨_, h⟩ ↦ hc.exists_continuous_eq_sub_of_bddAbove h,
    fun h ↦ ⟨x₀, bddAbove_of_exists_continuous_eq_sub h x₀⟩⟩

end GroupAction

end IsContinuousCocycle

end MulAction

/-! ### Section 2: Discrete-Time Topological Gottschalk–Hedlund for Minimal Homeomorphisms -/

namespace Homeomorph

section MinimalHomeo

variable {X : Type*} [TopologicalSpace X]

/-- A homeomorphism $f : X \simeq_t X$ is minimal if the two-sided $\mathbb{Z}$-orbit
$\{f^n(x) \mid n \in \mathbb{Z}\}$ of every point $x \in X$ is dense in $X$. -/
def IsMinimalHomeo (f : X ≃ₜ X) : Prop :=
  ∀ x : X, Dense (range fun n : ℤ ↦ (f ^ n) x)

lemma isMinimalHomeo_def (f : X ≃ₜ X) :
    IsMinimalHomeo f = ∀ x : X, Dense (range fun n : ℤ ↦ (f ^ n) x) := rfl

@[simp, grind =]
lemma isMinimalHomeo_iff (f : X ≃ₜ X) :
    IsMinimalHomeo f ↔ ∀ x : X, Dense (range fun n : ℤ ↦ (f ^ n) x) := Iff.rfl

/-- Natural-number powers of a homeomorphism agree with function iteration: $(f^n)(x) = f^{[n]}(x)$.
-/
theorem pow_apply (f : X ≃ₜ X) : ∀ (n : ℕ) (x : X), (f ^ n) x = f^[n] x
  | 0, _ => rfl
  | n + 1, x => by
    rw [pow_succ', Homeomorph.mul_apply, pow_apply f n x, Function.iterate_succ_apply']

/-- Bridge between `Homeomorph.IsMinimalHomeo` and `AddAction.IsMinimal` for `f.flow.toAddAction`.
-/
theorem isMinimalHomeo_iff_addAction_isMinimal (f : X ≃ₜ X) :
    IsMinimalHomeo f ↔ @AddAction.IsMinimal ℤ X _ _ f.flow.toAddAction := by
  let _ : AddAction ℤ X := f.flow.toAddAction
  exact ⟨fun hf ↦ ⟨hf⟩, fun hf ↦ hf.dense_orbit⟩

/-- On a compact space $X$, every point has a dense forward $\mathbb{N}$-orbit under a minimal
homeomorphism $f : X \simeq_t X$ (via Gottschalk's syndetic return-time theorem in $\mathbb{Z}$).
-/
theorem IsMinimalHomeo.dense_range_iterate [CompactSpace X] {f : X ≃ₜ X} (hf : IsMinimalHomeo f)
    (x₀ : X) : Dense (range fun n : ℕ ↦ f^[n] x₀) := by
  let _ : AddAction ℤ X := f.flow.toAddAction
  have _ : ContinuousConstVAdd ℤ X := ⟨fun n ↦ (f ^ n).continuous⟩
  have hmin : AddAction.IsMinimal ℤ X := (isMinimalHomeo_iff_addAction_isMinimal f).mp hf
  refine dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_
  rcases Set.isAddSyndeticSet_iff.mp
    ((AddAction.isMinimal_iff_forall_isAddSyndeticSet_returnTimes.mp hmin) x₀ hUo hUne) with ⟨F, hF⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rcases hF 0 with ⟨_, ht, _⟩; exact (Finset.notMem_empty _ ht).elim
  · let m : ℤ := F.sup' hFne (fun t : ℤ ↦ -t)
    rcases hF m with ⟨t, htF, htm⟩
    have hle : -t ≤ m := F.le_sup' (fun z : ℤ ↦ -z) htF
    let k : ℕ := (t + m).toNat
    have hk : (k : ℤ) = t + m := Int.toNat_of_nonneg (by omega)
    refine ⟨f^[k] x₀, ?_, k, rfl⟩
    rw [AddAction.mem_returnTimes_iff] at htm
    change (f ^ (t + m)) x₀ ∈ U at htm
    rwa [← hk, zpow_natCast, pow_apply] at htm

/-- On a compact space $X$, the forward power orbit $\{(f^n)(x_0) \mid n \in \mathbb{N}\}$ of every
point is dense under a minimal homeomorphism $f : X \simeq_t X$. -/
theorem IsMinimalHomeo.dense_range_pow [CompactSpace X] {f : X ≃ₜ X} (hf : IsMinimalHomeo f)
    (x₀ : X) : Dense (range fun n : ℕ ↦ (f ^ n) x₀) := by
  simpa only [pow_apply] using hf.dense_range_iterate x₀

/-- Two-sided integer Birkhoff sum cocycle associated to $f : X \simeq_t X$ and
$\varphi : X \to \mathbb{R}$, extending `birkhoffSum f φ n x` for $n \ge 0$ to all $n \in
\mathbb{Z}$. -/
def zBirkhoffSum (f : X ≃ₜ X) (φ : X → ℝ) : ℤ → X → ℝ
  | Int.ofNat n, x => birkhoffSum f φ n x
  | Int.negSucc n, x => -birkhoffSum f φ (n + 1) ((f ^ Int.negSucc n) x)

@[simp, grind =]
lemma zBirkhoffSum_ofNat (f : X ≃ₜ X) (φ : X → ℝ) (n : ℕ) (x : X) :
    zBirkhoffSum f φ (n : ℤ) x = birkhoffSum f φ n x := rfl

@[simp, grind =]
lemma zBirkhoffSum_negSucc (f : X ≃ₜ X) (φ : X → ℝ) (n : ℕ) (x : X) :
    zBirkhoffSum f φ (Int.negSucc n) x = -birkhoffSum f φ (n + 1) ((f ^ Int.negSucc n) x) := rfl

@[simp]
lemma zBirkhoffSum_zero (f : X ≃ₜ X) (φ : X → ℝ) (x : X) : zBirkhoffSum f φ 0 x = 0 :=
  birkhoffSum_zero_apply f φ x

@[simp]
lemma zBirkhoffSum_one (f : X ≃ₜ X) (φ : X → ℝ) (x : X) : zBirkhoffSum f φ 1 x = φ x :=
  birkhoffSum_one_apply f φ x

/-- Forward unit-step recurrence $S_{n+1}\varphi(x) = S_n\varphi(x) + \varphi(f^n(x))$ for all
$n \in \mathbb{Z}$. -/
theorem zBirkhoffSum_add_one (f : X ≃ₜ X) (φ : X → ℝ) (n : ℤ) (x : X) :
    zBirkhoffSum f φ (n + 1) x = zBirkhoffSum f φ n x + φ ((f ^ n) x) := by
  cases n with
  | ofNat k =>
    change birkhoffSum f φ (k + 1) x = birkhoffSum f φ k x + φ ((f ^ (k : ℤ)) x)
    rw [birkhoffSum_succ_apply, zpow_natCast, pow_apply]
  | negSucc k =>
    cases k with
    | zero =>
      have h1 : Int.negSucc 0 + 1 = (0 : ℤ) := rfl
      rw [h1, zBirkhoffSum_zero, zBirkhoffSum_negSucc, birkhoffSum_one_apply]; ring
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      have hstep : f ((f ^ Int.negSucc (m + 1)) x) = (f ^ Int.negSucc m) x := by
        change (f ^ (1 : ℤ) * f ^ Int.negSucc (m + 1)) x = _
        rw [← zpow_add, show (1 : ℤ) + Int.negSucc (m + 1) = Int.negSucc m by omega]
      have hsucc := birkhoffSum_succ_apply' f φ (m + 1) ((f ^ Int.negSucc (m + 1)) x)
      rw [hstep] at hsucc
      rw [h1, zBirkhoffSum_negSucc, zBirkhoffSum_negSucc, hsucc]; ring

/-- Backward unit-step recurrence $S_{n-1}\varphi(x) = S_n\varphi(x) - \varphi(f^{n-1}(x))$ for all
$n \in \mathbb{Z}$. -/
theorem zBirkhoffSum_sub_one (f : X ≃ₜ X) (φ : X → ℝ) (n : ℤ) (x : X) :
    zBirkhoffSum f φ (n - 1) x = zBirkhoffSum f φ n x - φ ((f ^ (n - 1)) x) := by
  have h := zBirkhoffSum_add_one f φ (n - 1) x; rw [sub_add_cancel] at h; linarith

/-- Additive cocycle identity $S_{a+b}\varphi(x) = S_b\varphi(x) + S_a\varphi(f^b(x))$ for all
$a, b \in \mathbb{Z}$. -/
theorem zBirkhoffSum_add (f : X ≃ₜ X) (φ : X → ℝ) (a b : ℤ) (x : X) :
    zBirkhoffSum f φ (a + b) x = zBirkhoffSum f φ b x + zBirkhoffSum f φ a ((f ^ b) x) := by
  induction a using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have h2 : (f ^ ((m : ℤ) + b)) x = (f ^ (m : ℤ)) ((f ^ b) x) := by
      rw [zpow_add, Homeomorph.mul_apply]
    rw [show ((m : ℤ) + 1) + b = ((m : ℤ) + b) + 1 by omega, zBirkhoffSum_add_one, ih, h2,
      zBirkhoffSum_add_one]; ring
  | pred m ih =>
    have h2 : (f ^ (-(m : ℤ) + b - 1)) x = (f ^ (-(m : ℤ) - 1)) ((f ^ b) x) := by
      rw [show -(m : ℤ) + b - 1 = (-(m : ℤ) - 1) + b by omega, zpow_add, Homeomorph.mul_apply]
    rw [show (-(m : ℤ) - 1) + b = (-(m : ℤ) + b) - 1 by omega, zBirkhoffSum_sub_one, ih, h2,
      zBirkhoffSum_sub_one]; ring

private lemma continuous_birkhoffSum (f : X ≃ₜ X) {φ : X → ℝ} (hφ : Continuous φ) :
    ∀ n : ℕ, Continuous (birkhoffSum f φ n)
  | 0 => by rw [birkhoffSum_zero]; exact continuous_const
  | n + 1 => by
    rw [birkhoffSum_succ]
    exact (continuous_birkhoffSum f hφ n).add (hφ.comp (f.continuous.iterate n))

/-- Continuity of `Homeomorph.zBirkhoffSum f φ n` for every $n \in \mathbb{Z}$. -/
theorem continuous_zBirkhoffSum (f : X ≃ₜ X) {φ : X → ℝ} (hφ : Continuous φ) (n : ℤ) :
    Continuous (zBirkhoffSum f φ n) := by
  cases n with
  | ofNat k => exact continuous_birkhoffSum f hφ k
  | negSucc k =>
    exact ((continuous_birkhoffSum f hφ (k + 1)).comp (f ^ Int.negSucc k).continuous).neg

/-- Telescoping identity for forward Birkhoff sums of a coboundary $\psi \circ f - \psi$. -/
theorem birkhoffSum_sub_apply_self (f : X ≃ₜ X) (ψ : X → ℝ) (n : ℕ) (x : X) :
    birkhoffSum f (fun y ↦ ψ (f y) - ψ y) n x = ψ (f^[n] x) - ψ x := by
  induction n with
  | zero => simp [birkhoffSum_zero_apply]
  | succ k ih => rw [birkhoffSum_succ_apply, ih, Function.iterate_succ_apply']; ring

/-- On a compact space $X$, any continuous coboundary $\varphi(x) = \psi(f(x)) - \psi(x)$ has
bounded forward Birkhoff sums at every point $x_0 \in X$. -/
theorem bddAbove_birkhoffSum_of_exists_continuous_eq_sub [CompactSpace X] (f : X ≃ₜ X)
    {φ : X → ℝ} (h : ∃ ψ : X → ℝ, Continuous ψ ∧ ∀ x : X, φ x = ψ (f x) - ψ x) (x₀ : X) :
    BddAbove (range fun n : ℕ ↦ |birkhoffSum f φ n x₀|) := by
  rcases h with ⟨ψ, hψ, hcob⟩
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_norm.comp hψ)).bddAbove
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [show φ = fun y ↦ ψ (f y) - ψ y from funext hcob, birkhoffSum_sub_apply_self]
  calc |ψ (f^[n] x₀) - ψ x₀| ≤ |ψ (f^[n] x₀)| + |ψ x₀| := abs_sub _ _
    _ ≤ C + C := add_le_add (hC ⟨f^[n] x₀, rfl⟩) (hC ⟨x₀, rfl⟩)
    _ = 2 * C := by ring

/-- **Discrete-Time Topological Gottschalk–Hedlund Theorem** (negated-sign coboundary form): for a
minimal homeomorphism $f : X \simeq_t X$ on a compact Hausdorff space $X$ and a continuous
observable $\varphi : X \to \mathbb{R}$, boundedness of the one-sided forward Birkhoff sums
$\{|S_n\varphi(x_0)| \mid n \in \mathbb{N}\}$ at a single point $x_0 \in X$ yields a continuous
$\psi : X \to \mathbb{R}$ with $\varphi(x) = \psi(x) - \psi(f(x))$. -/
theorem exists_continuous_eq_sub_apply_of_bddAbove_birkhoffSum [CompactSpace X] [T2Space X]
    {f : X ≃ₜ X} (hf : IsMinimalHomeo f) {φ : X → ℝ} (hφ : Continuous φ) {x₀ : X}
    (hbdd : BddAbove (range fun n : ℕ ↦ |birkhoffSum f φ n x₀|)) :
    ∃ ψ : X → ℝ, Continuous ψ ∧ ∀ x : X, φ x = ψ x - ψ (f x) := by
  obtain ⟨B, hB⟩ := hbdd
  have hB_nonneg : 0 ≤ B := by
    have h0 : |birkhoffSum f φ 0 x₀| ≤ B := hB ⟨0, rfl⟩
    simpa [birkhoffSum_zero_apply] using h0
  have hfwd : ∀ (m k : ℕ), |birkhoffSum f φ k (f^[m] x₀)| ≤ 2 * B := fun m k ↦ by
    have hdiff : birkhoffSum f φ k (f^[m] x₀) =
        birkhoffSum f φ (m + k) x₀ - birkhoffSum f φ m x₀ := by
      linarith [birkhoffSum_add_right_apply f φ m k x₀]
    rw [hdiff]
    calc |birkhoffSum f φ (m + k) x₀ - birkhoffSum f φ m x₀|
        ≤ |birkhoffSum f φ (m + k) x₀| + |birkhoffSum f φ m x₀| := abs_sub _ _
      _ ≤ B + B := add_le_add (hB ⟨m + k, rfl⟩) (hB ⟨m, rfl⟩)
      _ = 2 * B := by ring
  have hall : ∀ (k : ℕ) (y : X), |birkhoffSum f φ k y| ≤ 2 * B := fun k y ↦ by
    have hcl : IsClosed {z : X | |birkhoffSum f φ k z| ≤ 2 * B} :=
      isClosed_le (continuous_abs.comp (continuous_birkhoffSum f hφ k)) continuous_const
    have hsub : range (fun m : ℕ ↦ f^[m] x₀) ⊆ {z : X | |birkhoffSum f φ k z| ≤ 2 * B} := by
      rintro _ ⟨m, rfl⟩; exact hfwd m k
    exact closure_minimal hsub hcl ((hf.dense_range_iterate x₀).closure_eq.symm ▸ mem_univ y)
  let _ : AddAction ℤ X := f.flow.toAddAction
  have _ : ContinuousConstSMul (Multiplicative ℤ) X :=
    ⟨fun g ↦ (f ^ Multiplicative.toAdd g).continuous⟩
  have _ : MulAction.IsMinimal (Multiplicative ℤ) X :=
    MulAction.isMinimal_multiplicative_iff.mpr ((isMinimalHomeo_iff_addAction_isMinimal f).mp hf)
  let c : Multiplicative ℤ → X → ℝ := fun g x ↦ zBirkhoffSum f φ (Multiplicative.toAdd g) x
  have hc : MulAction.IsContinuousCocycle (Multiplicative ℤ) c :=
    ⟨fun g ↦ continuous_zBirkhoffSum f hφ (Multiplicative.toAdd g),
      fun g₁ g₂ x ↦ zBirkhoffSum_add f φ (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) x⟩
  have hzbdd : BddAbove (range fun g : Multiplicative ℤ ↦ |c g x₀|) := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨g, rfl⟩
    dsimp only [c]
    cases Multiplicative.toAdd g with
    | ofNat k => change |birkhoffSum f φ k x₀| ≤ 2 * B; linarith [hB ⟨k, rfl⟩]
    | negSucc k => rw [zBirkhoffSum_negSucc, abs_neg]; exact hall (k + 1) ((f ^ Int.negSucc k) x₀)
  obtain ⟨ψ, hψ, hcob⟩ := hc.exists_continuous_eq_sub_of_bddAbove hzbdd
  refine ⟨ψ, hψ, fun x ↦ ?_⟩
  have hact : Multiplicative.ofAdd (1 : ℤ) • x = f x := by
    change (f ^ (1 : ℤ)) x = f x; simp
  simpa only [c, toAdd_ofAdd, zBirkhoffSum_one, hact] using hcob (Multiplicative.ofAdd (1 : ℤ)) x

/-- **Discrete-Time Topological Gottschalk–Hedlund Theorem**: for a minimal homeomorphism
$f : X \simeq_t X$ on a compact Hausdorff space $X$ and a continuous observable
$\varphi : X \to \mathbb{R}$, boundedness of the one-sided forward Birkhoff sums
$\{|S_n\varphi(x_0)| \mid n \in \mathbb{N}\}$ at a single point $x_0 \in X$ yields a continuous
$\psi : X \to \mathbb{R}$ with $\varphi(x) = \psi(f(x)) - \psi(x)$. -/
theorem exists_continuous_eq_sub_of_bddAbove_birkhoffSum [CompactSpace X] [T2Space X]
    {f : X ≃ₜ X} (hf : IsMinimalHomeo f) {φ : X → ℝ} (hφ : Continuous φ) {x₀ : X}
    (hbdd : BddAbove (range fun n : ℕ ↦ |birkhoffSum f φ n x₀|)) :
    ∃ ψ : X → ℝ, Continuous ψ ∧ ∀ x : X, φ x = ψ (f x) - ψ x := by
  obtain ⟨ψ, hψ, hcob⟩ := exists_continuous_eq_sub_apply_of_bddAbove_birkhoffSum hf hφ hbdd
  exact ⟨-ψ, hψ.neg, fun x ↦ by simp only [Pi.neg_apply]; linarith [hcob x]⟩

/-- **Pointwise Discrete-Time Gottschalk–Hedlund Equivalence**: at any $x_0 \in X$, boundedness of
forward Birkhoff sums is equivalent to $\varphi(x) = \psi(f(x)) - \psi(x)$ for continuous $\psi$. -/
theorem bddAbove_birkhoffSum_iff_exists_continuous_eq_sub [CompactSpace X] [T2Space X]
    {f : X ≃ₜ X} (hf : IsMinimalHomeo f) {φ : X → ℝ} (hφ : Continuous φ) (x₀ : X) :
    BddAbove (range fun n : ℕ ↦ |birkhoffSum f φ n x₀|) ↔
      ∃ ψ : X → ℝ, Continuous ψ ∧ ∀ x : X, φ x = ψ (f x) - ψ x :=
  ⟨exists_continuous_eq_sub_of_bddAbove_birkhoffSum hf hφ,
    fun h ↦ bddAbove_birkhoffSum_of_exists_continuous_eq_sub f h x₀⟩

/-- **Discrete-Time Topological Gottschalk–Hedlund Equivalence**: on a nonempty compact Hausdorff
space $X$, forward Birkhoff-sum boundedness at some $x_0 \in X$ is equivalent to
$\varphi(x) = \psi(f(x)) - \psi(x)$ for a continuous $\psi : X \to \mathbb{R}$. -/
theorem exists_bddAbove_birkhoffSum_iff_exists_continuous_eq_sub [CompactSpace X] [T2Space X]
    [Nonempty X] {f : X ≃ₜ X} (hf : IsMinimalHomeo f) {φ : X → ℝ} (hφ : Continuous φ) :
    (∃ x₀ : X, BddAbove (range fun n : ℕ ↦ |birkhoffSum f φ n x₀|)) ↔
      ∃ ψ : X → ℝ, Continuous ψ ∧ ∀ x : X, φ x = ψ (f x) - ψ x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨fun ⟨_, h⟩ ↦ exists_continuous_eq_sub_of_bddAbove_birkhoffSum hf hφ h,
    fun h ↦ ⟨x₀, bddAbove_birkhoffSum_of_exists_continuous_eq_sub f h x₀⟩⟩

/-- Negated-sign pointwise equivalence: forward Birkhoff-sum boundedness at $x_0$ is equivalent to
$\varphi(x) = \psi(x) - \psi(f(x))$ for a continuous $\psi : X \to \mathbb{R}$. -/
theorem bddAbove_birkhoffSum_iff_exists_continuous_eq_sub_apply [CompactSpace X] [T2Space X]
    {f : X ≃ₜ X} (hf : IsMinimalHomeo f) {φ : X → ℝ} (hφ : Continuous φ) (x₀ : X) :
    BddAbove (range fun n : ℕ ↦ |birkhoffSum f φ n x₀|) ↔
      ∃ ψ : X → ℝ, Continuous ψ ∧ ∀ x : X, φ x = ψ x - ψ (f x) := by
  rw [bddAbove_birkhoffSum_iff_exists_continuous_eq_sub hf hφ x₀]
  exact ⟨fun ⟨ψ, hψ, h⟩ ↦ ⟨-ψ, hψ.neg, fun x ↦ by simp only [Pi.neg_apply]; linarith [h x]⟩,
    fun ⟨ψ, hψ, h⟩ ↦ ⟨-ψ, hψ.neg, fun x ↦ by simp only [Pi.neg_apply]; linarith [h x]⟩⟩

end MinimalHomeo

end Homeomorph

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses on `UnitAddCircle` and `ℤ` -/

private lemma half_ne_zero_unitAddCircle : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h0
  rcases (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0 with ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * n : ℤ) : ℝ) = 1)
  omega

namespace MulAction.IsContinuousCocycle

section Witnesses

/-- Positive active witness on `UnitAddCircle`: the minimal translation action of
`Multiplicative UnitAddCircle` on `UnitAddCircle` admits a nonzero bounded continuous cocycle. -/
theorem exists_nontrivial_bounded_unitAddCircle :
    ∃ c : Multiplicative UnitAddCircle → UnitAddCircle → ℝ,
      IsContinuousCocycle (Multiplicative UnitAddCircle) c ∧
      (∃ g z, c g z ≠ 0) ∧
      (∃ z₀, BddAbove (range fun g : Multiplicative UnitAddCircle ↦ |c g z₀|)) := by
  let φ : UnitAddCircle → ℝ := fun z ↦ dist z (0 : UnitAddCircle)
  have hφ : Continuous φ := continuous_id.dist continuous_const
  let c : Multiplicative UnitAddCircle → UnitAddCircle → ℝ := fun g z ↦ φ z - φ (g • z)
  have hc : IsContinuousCocycle (Multiplicative UnitAddCircle) c := of_coboundary hφ
  let z : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  refine ⟨c, hc, ⟨Multiplicative.ofAdd (-z), z, ?_⟩,
    (hc.exists_bddAbove_iff_exists_continuous_eq_sub).mpr ⟨φ, hφ, fun _ _ ↦ rfl⟩⟩
  have hgz : Multiplicative.ofAdd (-z) • z = (0 : UnitAddCircle) := neg_add_cancel z
  simp only [c, φ, hgz, dist_self, sub_zero]
  exact (dist_pos.mpr half_ne_zero_unitAddCircle).ne'

/-- Negative witness on `UnitAddCircle`: constant `1` is not a continuous additive cocycle. -/
theorem not_isContinuousCocycle_const_one_unitAddCircle :
    ¬ IsContinuousCocycle (Multiplicative UnitAddCircle) (fun _ (_ : UnitAddCircle) ↦ (1 : ℝ)) :=
  not_const_one

/-- Unbounded continuous cocycle witness for `Multiplicative ℤ` acting on `ℤ`. -/
theorem exists_unbounded_int :
    ∃ c : Multiplicative ℤ → ℤ → ℝ,
      IsContinuousCocycle (Multiplicative ℤ) c ∧
      ¬ BddAbove (range fun g : Multiplicative ℤ ↦ |c g (0 : ℤ)|) := by
  let c : Multiplicative ℤ → ℤ → ℝ := fun g _ ↦ ((Multiplicative.toAdd g : ℤ) : ℝ)
  refine ⟨c, ⟨fun _ ↦ continuous_const, fun f g _ ↦ by simp [c, add_comm]⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hle : |(n : ℝ)| ≤ B := by simpa [c] using hB ⟨Multiplicative.ofAdd (n : ℤ), rfl⟩
  rw [abs_of_nonneg (Nat.cast_nonneg n)] at hle; linarith

/-- Positive and negative witnesses for `IsSkewInvariantCompact` on `UnitAddCircle × ℝ`. -/
theorem isSkewInvariantCompact_witnesses_unitAddCircle :
    let c : Multiplicative UnitAddCircle → UnitAddCircle → ℝ := fun _ _ ↦ 0
    IsSkewInvariantCompact c ((univ : Set UnitAddCircle) ×ˢ ({0} : Set ℝ)) ∧
      ¬ IsSkewInvariantCompact c (∅ : Set (UnitAddCircle × ℝ)) ∧
      ¬ IsSkewInvariantCompact c (univ : Set (UnitAddCircle × ℝ)) := by
  intro c
  refine ⟨⟨⟨(0, 0), mem_univ _, rfl⟩, isCompact_univ.prod isCompact_singleton, fun g p hp ↦ ?_⟩,
    not_isSkewInvariantCompact_empty c, fun huniv ↦ ?_⟩
  · exact ⟨mem_univ _, by simpa only [skewAct_snd, c, sub_zero, mem_singleton_iff] using hp.2⟩
  · have hR : IsCompact (univ : Set ℝ) := by
      have h := huniv.2.1.image continuous_snd
      rwa [image_univ, Prod.snd_surjective.range_eq] at h
    exact not_compactSpace_iff.mpr (by infer_instance) (isCompact_univ_iff.mp hR)

end Witnesses

end MulAction.IsContinuousCocycle

namespace Homeomorph

section Witnesses

/-- Every irrational rotation $x \mapsto x + [\alpha]$ on `UnitAddCircle` is a minimal
homeomorphism. -/
theorem isMinimalHomeo_circleRot {α : ℝ} (hα : Irrational α) :
    IsMinimalHomeo (Dynamics.circleRotHomeomorph (α : UnitAddCircle)) :=
  (isMinimalHomeo_iff_addAction_isMinimal _).mpr (Dynamics.isMinimal_circleRotAddAction hα)

/-- The identity homeomorphism on `UnitAddCircle` is not minimal. -/
theorem not_isMinimalHomeo_refl_unitAddCircle :
    ¬ IsMinimalHomeo (Homeomorph.refl UnitAddCircle) := by
  intro hmin
  have h0 : (range fun n : ℤ ↦ ((Homeomorph.refl UnitAddCircle) ^ n) (0 : UnitAddCircle)) =
      {0} := by
    ext x
    simp only [mem_range, mem_singleton_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hx ↦ ⟨0, by simpa using hx.symm⟩⟩
    have hpow : ((Homeomorph.refl UnitAddCircle) ^ n) (0 : UnitAddCircle) = 0 := by
      change ((1 : UnitAddCircle ≃ₜ UnitAddCircle) ^ n) 0 = 0; rw [one_zpow]; rfl
    exact (hpow.symm.trans hn).symm
  have hdense := hmin 0
  rw [h0, dense_iff_closure_eq, isClosed_singleton.closure_eq] at hdense
  exact half_ne_zero_unitAddCircle (mem_singleton_iff.mp (hdense.symm ▸ mem_univ _))

/-- Active minimal homeomorphism coboundary witness on `UnitAddCircle` via irrational rotation by
$\sqrt{2}$ with a nonzero continuous observable having bounded forward Birkhoff sums. -/
theorem exists_nontrivial_minimal_coboundary_unitAddCircle :
    let f : UnitAddCircle ≃ₜ UnitAddCircle :=
      Dynamics.circleRotHomeomorph ((Real.sqrt 2 : ℝ) : UnitAddCircle)
    IsMinimalHomeo f ∧
      ∃ φ : UnitAddCircle → ℝ, Continuous φ ∧ (∃ x, φ x ≠ 0) ∧
        BddAbove (range fun n : ℕ ↦ |birkhoffSum f φ n 0|) ∧
        ∃ ψ : UnitAddCircle → ℝ, Continuous ψ ∧ ∀ x, φ x = ψ (f x) - ψ x := by
  intro f
  have hf : IsMinimalHomeo f := isMinimalHomeo_circleRot irrational_sqrt_two
  let ψ : UnitAddCircle → ℝ := fun z ↦ dist z (0 : UnitAddCircle)
  have hψ : Continuous ψ := continuous_id.dist continuous_const
  let φ : UnitAddCircle → ℝ := fun z ↦ ψ (f z) - ψ z
  have hφ : Continuous φ := (hψ.comp f.continuous).sub hψ
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : UnitAddCircle) ≠ 0 := by
    intro h0
    rcases (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0 with ⟨n, hn⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    exact irrational_sqrt_two ⟨n, hn⟩
  have hφ0 : φ 0 ≠ 0 := by
    simp only [φ, ψ, f, Dynamics.circleRotHomeomorph_apply, zero_add, dist_self, sub_zero]
    exact (dist_pos.mpr hsqrt_ne).ne'
  refine ⟨hf, φ, hφ, ⟨0, hφ0⟩,
    (bddAbove_birkhoffSum_iff_exists_continuous_eq_sub hf hφ 0).mpr ⟨ψ, hψ, fun _ ↦ rfl⟩,
    ψ, hψ, fun _ ↦ rfl⟩

/-- Negative sharpness witness on `UnitAddCircle`: for any irrational rotation $f_\alpha$, the
constant observable $\varphi \equiv 1$ has unbounded forward Birkhoff sums and is not a continuous
coboundary. -/
theorem not_bddAbove_birkhoffSum_const_one_circleRot {α : ℝ} (hα : Irrational α)
    (x₀ : UnitAddCircle) :
    let f : UnitAddCircle ≃ₜ UnitAddCircle := Dynamics.circleRotHomeomorph (α : UnitAddCircle)
    ¬ BddAbove (range fun n : ℕ ↦ |birkhoffSum f (fun _ ↦ (1 : ℝ)) n x₀|) ∧
      ¬ ∃ ψ : UnitAddCircle → ℝ, Continuous ψ ∧ ∀ x, (1 : ℝ) = ψ (f x) - ψ x := by
  intro f
  have hnotbdd : ¬ BddAbove (range fun n : ℕ ↦ |birkhoffSum f (fun _ ↦ (1 : ℝ)) n x₀|) := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have hsum : birkhoffSum f (fun _ ↦ (1 : ℝ)) n x₀ = (n : ℝ) := by simp [birkhoffSum]
    have hle : |(n : ℝ)| ≤ B := by
      have h : |birkhoffSum f (fun _ ↦ (1 : ℝ)) n x₀| ≤ B := hB ⟨n, rfl⟩
      rwa [hsum] at h
    rw [abs_of_nonneg (Nat.cast_nonneg n)] at hle; linarith
  exact ⟨hnotbdd, fun hcob ↦
    hnotbdd ((bddAbove_birkhoffSum_iff_exists_continuous_eq_sub
      (isMinimalHomeo_circleRot hα) continuous_const x₀).mpr hcob)⟩

end Witnesses

end Homeomorph

end
