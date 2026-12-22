module

public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Topological Entropy of Group Actions and Independence Sets

Action dynamical covers, Bowen dynamical metrics, open-cover and metric topological entropies
along sequences `F : ℕ → Set G` against a reference measure `μ`, uniform-lattice entropy descent,
Kerr–Li independence sets, and non-vacuity/sharpness witnesses.

## Main declarations

- **Dynamical covers**: `Dynamics.actionDynSetCover`, `Dynamics.actionDynSetCover_singleton`,
  `Dynamics.coverPreimage_actionDynSetCover`, `Dynamics.subcoverMincard_actionDynSetCover_union_le`,
  `Dynamics.subcoverMincard_actionDynSetCover_mul_finset_le`, `Dynamics.actionDynSetCover_subgroup`,
  `Dynamics.subcoverMincard_actionDynSetCover_of_equivariant`,
  `Dynamics.IsOpenCover.actionDynSetCover_univ`.
- **Action Bowen metrics**: `Dynamics.actionBowenDist`, `Dynamics.actionBowenBall`,
  `Dynamics.IsActionSpanning`, `Dynamics.actionSpanMincard`, `Dynamics.IsActionSeparated`,
  `Dynamics.actionSepMaxcard`, `Dynamics.actionSpanMincard_le_actionSepMaxcard`,
  `Dynamics.actionSepMaxcard_le_actionSpanMincard_half`,
  `Dynamics.actionSpanMincard_le_subcoverMincard_balls`,
  `Dynamics.exists_pos_subcoverMincard_actionDynSetCover_le_actionSpanMincard`.
- **Entropy & lattice descent**: `Dynamics.foelnerExpGrowthSup`, `Dynamics.actionCoverEntropyOf`,
  `Dynamics.actionCoverEntropy`, `Dynamics.actionMetricEntropy`,
  `Dynamics.actionCoverEntropy_eq_actionMetricEntropy`,
  `Dynamics.actionCoverEntropy_univ_homeomorph`, `Dynamics.actionMetricEntropy_univ_homeomorph`,
  `Dynamics.actionCoverEntropy_le_mul_lattice`, `Dynamics.actionCoverEntropy_lattice_pos_of_pos`.
- **Independence sets & witnesses**: `Dynamics.IsIndependenceSet`,
  `Dynamics.IsIndependenceSet.mul_singleton`, `Dynamics.isIndependenceSet_iUnion_of_monotone`,
  `Dynamics.IsIndependenceSet.exists_orbit_realization`,
  `Dynamics.two_pow_card_le_subcoverMincard_of_isIndependenceSet`,
  `Dynamics.isIndependenceSet_and_actionCoverEntropy_pos_shift_bool`,
  `Dynamics.actionCoverEntropy_trivial_fin_two_and_not_isIndependenceSet`,
  `Dynamics.actionCoverEntropy_trivial_unit_Icc_eq_top`.
-/

@[expose] public section

open ENNReal EReal Filter Function MeasureTheory Set
open scoped Finset NNReal Pointwise symmDiff Topology Uniformity

namespace Dynamics

section ActionCovers

variable {G X Y : Type*}

/-- Dynamical cover $\mathcal{C}_G^{(K)}$ of $C \subseteq \mathcal{P}(X)$ along $K \subseteq G$:
equal to $\{X\}$ when $K = \emptyset$, and to the family of intersections
$\bigcap_{g \in K} (g \cdot \,\cdot)^{-1}(A_g)$ ($A_g \in C$) when $K \neq \emptyset$. -/
def actionDynSetCover [SMul G X] (K : Set G) (C : Set (Set X)) : Set (Set X) :=
  {E | (K = ∅ ∧ E = Set.univ) ∨
    (K.Nonempty ∧ ∃ A : K → Set X, (∀ g : K, A g ∈ C) ∧
      E = ⋂ g : K, (fun x ↦ (g : G) • x) ⁻¹' A g)}

/-- Definitional unfolding of `actionDynSetCover`. -/
theorem actionDynSetCover_def [SMul G X] (K : Set G) (C : Set (Set X)) :
    actionDynSetCover K C = {E | (K = ∅ ∧ E = Set.univ) ∨
      (K.Nonempty ∧ ∃ A : K → Set X, (∀ g : K, A g ∈ C) ∧
        E = ⋂ g : K, (fun x ↦ (g : G) • x) ⁻¹' A g)} := rfl

/-- At `K = ∅`, `actionDynSetCover ∅ C` is `{Set.univ}`. -/
@[simp, grind =] theorem actionDynSetCover_empty [SMul G X] (C : Set (Set X)) :
    actionDynSetCover (∅ : Set G) C = {Set.univ} := by ext; simp [actionDynSetCover_def]

/-- For nonempty `K : Set G`, membership characterization of `actionDynSetCover K C`. -/
@[simp, grind =] theorem mem_actionDynSetCover_of_nonempty [SMul G X] {K : Set G} (hK : K.Nonempty)
    {C : Set (Set X)} {E : Set X} :
    E ∈ actionDynSetCover K C ↔
      ∃ A : K → Set X, (∀ g : K, A g ∈ C) ∧ E = ⋂ g : K, (fun x ↦ (g : G) • x) ⁻¹' A g := by
  simp [actionDynSetCover_def, hK, hK.ne_empty]

/-- At a singleton `{g}`, `actionDynSetCover {g} C` equals `coverPreimage (g • ·) C`. -/
theorem actionDynSetCover_singleton [SMul G X] (g : G) (C : Set (Set X)) :
    actionDynSetCover ({g} : Set G) C = coverPreimage (fun x : X ↦ g • x) C := by
  ext E; rw [mem_actionDynSetCover_of_nonempty (singleton_nonempty g), mem_coverPreimage_iff]
  refine ⟨fun ⟨A, hA, hE⟩ ↦ ⟨A ⟨g, mem_singleton g⟩, hA _, by ext x; simp [hE]⟩,
    fun ⟨B, hBC, hBE⟩ ↦ ⟨fun _ ↦ B, fun _ ↦ hBC, by ext x; simp [← hBE]⟩⟩

/-- At `{1}`, `actionDynSetCover {1} C` equals `C`. -/
@[simp] theorem actionDynSetCover_singleton_one [Monoid G] [MulAction G X] (C : Set (Set X)) :
    actionDynSetCover ({(1 : G)} : Set G) C = C := by
  rw [actionDynSetCover_singleton, show (fun x : X ↦ (1 : G) • x) = id from funext (one_smul G)]
  simp

/-- Subset antimonotonicity in `K`: if `K₁ ⊆ K₂`, `actionDynSetCover K₂ C` refines `K₁`. -/
theorem isCoverRefinement_actionDynSetCover_of_subset [SMul G X] {K₁ K₂ : Set G}
    (hK : K₁ ⊆ K₂) (C : Set (Set X)) :
    IsCoverRefinement (actionDynSetCover K₂ C) (actionDynSetCover K₁ C) := by
  rcases K₁.eq_empty_or_nonempty with rfl | hK₁
  · rw [actionDynSetCover_empty]; exact fun E _ ↦ ⟨Set.univ, mem_singleton _, subset_univ E⟩
  · intro E hE; obtain ⟨A, hAC, rfl⟩ := (mem_actionDynSetCover_of_nonempty (hK₁.mono hK)).mp hE
    exact ⟨⋂ g : K₁, (fun x ↦ (g : G) • x) ⁻¹' A ⟨g.val, hK g.property⟩,
      (mem_actionDynSetCover_of_nonempty hK₁).mpr ⟨_, fun g ↦ hAC ⟨g.val, hK g.property⟩, Eq.refl
          _⟩,
      fun x hx ↦ mem_iInter.mpr fun g ↦ (mem_iInter.mp hx) ⟨g.val, hK g.property⟩⟩

/-- Monotonicity of `subcoverMincard` in `K`: `K₁ ⊆ K₂ → N(S, C_G^{(K₁)}) ≤ N(S, C_G^{(K₂)})`. -/
theorem subcoverMincard_actionDynSetCover_mono [SMul G X] (S : Set X) {K₁ K₂ : Set G}
    (hK : K₁ ⊆ K₂) (C : Set (Set X)) :
    subcoverMincard S (actionDynSetCover K₁ C) ≤ subcoverMincard S (actionDynSetCover K₂ C) :=
  (isCoverRefinement_actionDynSetCover_of_subset hK C).subcoverMincard_le S

/-- Cover refinement passes to `actionDynSetCover K`. -/
theorem IsCoverRefinement.actionDynSetCover [SMul G X] {C D : Set (Set X)}
    (hCD : IsCoverRefinement C D) (K : Set G) :
    IsCoverRefinement (Dynamics.actionDynSetCover K C) (Dynamics.actionDynSetCover K D) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · rw [actionDynSetCover_empty, actionDynSetCover_empty]
  · intro E hE; obtain ⟨A, hAC, rfl⟩ := (mem_actionDynSetCover_of_nonempty hK).mp hE
    choose B hBD hAB using fun g ↦ hCD (A g) (hAC g)
    exact ⟨⋂ g : K, (fun x ↦ (g : G) • x) ⁻¹' B g,
      (mem_actionDynSetCover_of_nonempty hK).mpr ⟨B, hBD, Eq.refl _⟩,
      iInter_mono fun g ↦ preimage_mono (hAB g)⟩

/-- Right-shift pullback identity: `coverPreimage (g • ·) (actionDynSetCover K C) =
actionDynSetCover (K * {g}) C` for nonempty `K ⊆ G`. -/
theorem coverPreimage_actionDynSetCover [Group G] [MulAction G X] {K : Set G} (hK : K.Nonempty)
    (g : G) (C : Set (Set X)) :
    coverPreimage (fun x : X ↦ g • x) (actionDynSetCover K C) =
      actionDynSetCover (K * ({g} : Set G)) C := by
  ext E
  rw [mem_coverPreimage_iff, mem_actionDynSetCover_of_nonempty (hK.mul (singleton_nonempty g))]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hF, rfl⟩; obtain ⟨A, hAC, rfl⟩ := (mem_actionDynSetCover_of_nonempty hK).mp hF
    refine ⟨fun h ↦ A ⟨h.val * g⁻¹, by
      obtain ⟨k, hk, _, h1, h2⟩ := Set.mem_mul.mp h.property
      rw [mem_singleton_iff.mp h1] at h2; simpa [← h2, mul_assoc] using hk⟩, fun _ ↦ hAC _, by
      ext x; simp only [Set.mem_preimage, mem_iInter]
      refine ⟨fun hx ⟨h, hh⟩ ↦ ?_, fun hx ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨k, hk, _, h1, h2⟩ := Set.mem_mul.mp hh
        rw [mem_singleton_iff.mp h1] at h2; subst h2; simpa [mul_assoc, mul_smul] using hx ⟨k, hk⟩
      · simpa [mul_assoc, mul_smul] using hx ⟨k * g, Set.mul_mem_mul hk (mem_singleton g)⟩⟩
  · rintro ⟨B, hBC, rfl⟩
    refine ⟨⋂ k : K, (fun x ↦ (k : G) • x) ⁻¹' B ⟨k.val * g, Set.mul_mem_mul k.property
        (mem_singleton g)⟩,
      (mem_actionDynSetCover_of_nonempty hK).mpr ⟨_, fun _ ↦ hBC _, rfl⟩, by
        ext x; simp only [Set.mem_preimage, mem_iInter]
        refine ⟨fun hx ⟨h, hh⟩ ↦ ?_, fun hx ⟨k, hk⟩ ↦ ?_⟩
        · obtain ⟨k, hk, _, h1, h2⟩ := Set.mem_mul.mp hh
          rw [mem_singleton_iff.mp h1] at h2; subst h2; simpa [mul_smul] using hx ⟨k, hk⟩
        · simpa [mul_smul] using hx ⟨k * g, Set.mul_mem_mul hk (mem_singleton g)⟩⟩

/-- Union join refinement: `coverJoin (actionDynSetCover K₁ C) (actionDynSetCover K₂ C)` refines
`actionDynSetCover (K₁ ∪ K₂) C`. -/
theorem isCoverRefinement_coverJoin_actionDynSetCover [SMul G X] (K₁ K₂ : Set G)
    (C : Set (Set X)) :
    IsCoverRefinement (coverJoin (actionDynSetCover K₁ C) (actionDynSetCover K₂ C))
      (actionDynSetCover (K₁ ∪ K₂) C) := by
  classical
  rcases K₁.eq_empty_or_nonempty with rfl | hK₁
  · rw [empty_union]; exact isCoverRefinement_coverJoin_right _ _
  rcases K₂.eq_empty_or_nonempty with rfl | hK₂
  · rw [union_empty]; exact isCoverRefinement_coverJoin_left _ _
  rintro E ⟨E₁, hE₁, E₂, hE₂, rfl⟩
  obtain ⟨A₁, hA₁, rfl⟩ := (mem_actionDynSetCover_of_nonempty hK₁).mp hE₁
  obtain ⟨A₂, hA₂, rfl⟩ := (mem_actionDynSetCover_of_nonempty hK₂).mp hE₂
  let D : ↥(K₁ ∪ K₂) → Set X := fun g ↦ if hg : g.val ∈ K₁ then A₁ ⟨g.val, hg⟩
    else A₂ ⟨g.val, (mem_union g.val K₁ K₂).mp g.property |>.resolve_left hg⟩
  refine ⟨⋂ g : ↥(K₁ ∪ K₂), (fun x ↦ (g : G) • x) ⁻¹' D g,
    (mem_actionDynSetCover_of_nonempty (hK₁.mono subset_union_left)).mpr ⟨D, fun g ↦ by
      dsimp only [D]; split_ifs with hg; exacts [hA₁ ⟨g.val, hg⟩, hA₂ _], rfl⟩, fun x hx ↦ ?_⟩
  simp only [mem_inter_iff, mem_iInter, Set.mem_preimage] at hx ⊢
  intro g; dsimp only [D]; split_ifs with hg
  exacts [hx.1 ⟨g.val, hg⟩, hx.2 ⟨g.val, (mem_union g.val K₁ K₂).mp g.property |>.resolve_left hg⟩]

/-- Submultiplicativity of `subcoverMincard` over unions of acting sets. -/
theorem subcoverMincard_actionDynSetCover_union_le [SMul G X] (S : Set X) (K₁ K₂ : Set G)
    (C : Set (Set X)) :
    subcoverMincard S (actionDynSetCover (K₁ ∪ K₂) C) ≤
      subcoverMincard S (actionDynSetCover K₁ C) * subcoverMincard S (actionDynSetCover K₂ C) :=
  ((isCoverRefinement_coverJoin_actionDynSetCover K₁ K₂ C).subcoverMincard_le S).trans
    (subcoverMincard_coverJoin_le S _ _)

/-- Right-shift invariance of `subcoverMincard` on `Set.univ`:
`N(X, C_G^{(K * {g})}) = N(X, C_G^{(K)})`. -/
theorem subcoverMincard_actionDynSetCover_mul_singleton [Group G] [MulAction G X] (K : Set G)
    (g : G) (C : Set (Set X)) :
    subcoverMincard Set.univ (actionDynSetCover (K * ({g} : Set G)) C) =
      subcoverMincard Set.univ (actionDynSetCover K C) := by
  rcases K.eq_empty_or_nonempty with rfl | hK; · simp
  · rw [← coverPreimage_actionDynSetCover hK g C, subcoverMincard_coverPreimage,
      Set.image_univ, (MulAction.bijective g).2.range_eq]

/-- Finite-product subcover bound on `Set.univ`:
`N(X, C_G^{(K * T)}) ≤ N(X, C_G^{(K)}) ^ #T`. -/
theorem subcoverMincard_actionDynSetCover_mul_finset_le [Group G] [MulAction G X] (K : Set G)
    (T : Finset G) (C : Set (Set X)) :
    subcoverMincard Set.univ (actionDynSetCover (K * (T : Set G)) C) ≤
      subcoverMincard Set.univ (actionDynSetCover K C) ^ T.card := by
  classical
  induction T using Finset.induction with
  | empty =>
    rw [Finset.coe_empty, mul_empty, actionDynSetCover_empty, Finset.card_empty, pow_zero]
    rcases isEmpty_or_nonempty X with hX | _
    · rw [Set.univ_eq_empty_iff.mpr hX, subcoverMincard_empty]; exact bot_le
    · rw [subcoverMincard_singleton_univ Set.univ_nonempty]
  | insert g T hg ih =>
    rw [Finset.coe_insert, ← singleton_union, mul_union, Finset.card_insert_of_notMem hg, pow_succ']
    refine (subcoverMincard_actionDynSetCover_union_le _ _ _ _).trans ?_
    rw [subcoverMincard_actionDynSetCover_mul_singleton]; exact mul_le_mul_right ih _

/-- Subgroup restriction identity: for `L : Subgroup G` and `K ⊆ L`,
`actionDynSetCover K C` equals `actionDynSetCover (Subtype.val '' K) C`. -/
theorem actionDynSetCover_subgroup [Group G] [MulAction G X] (L : Subgroup G) (K : Set L)
    (C : Set (Set X)) :
    actionDynSetCover K C = actionDynSetCover ((Subtype.val : L → G) '' K) C := by
  rcases K.eq_empty_or_nonempty with rfl | hK; · simp
  ext E; rw [mem_actionDynSetCover_of_nonempty hK, mem_actionDynSetCover_of_nonempty (hK.image _)]
  constructor
  · rintro ⟨A, hAC, rfl⟩
    choose σ hσ using fun h : ↥((Subtype.val : L → G) '' K) ↦
      show ∃ k : K, (k.val : G) = h.val from by rcases h with ⟨_, k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
    refine ⟨fun h ↦ A (σ h), fun h ↦ hAC (σ h), by
      ext x; simp only [mem_iInter, Set.mem_preimage]
      refine ⟨fun hx h ↦ (show (h : G) • x = ((σ h : K).val : G) • x from hσ h ▸ rfl) ▸ hx (σ h),
        fun hx k ↦ ?_⟩
      let h : ↥((Subtype.val : L → G) '' K) := ⟨(k.val : G), k.val, k.property, rfl⟩
      exact (show (h : G) • x = (k.val : L) • x from rfl) ▸
        (Subtype.ext (Subtype.ext (hσ h)) : σ h = k) ▸ hx h⟩
  · rintro ⟨B, hBC, rfl⟩
    refine ⟨fun k ↦ B ⟨(k.val : G), k.val, k.property, rfl⟩, fun _ ↦ hBC _, by
      ext x; simp only [mem_iInter, Set.mem_preimage]
      exact ⟨fun hx ⟨k, hk⟩ ↦ hx ⟨(k : G), k, hk, rfl⟩, fun hx ⟨_, k, hk, rfl⟩ ↦ hx ⟨k, hk⟩⟩⟩

/-- Equivariant pullback identity along `φ : X → Y` for nonempty `K ⊆ G`. -/
theorem actionDynSetCover_coverPreimage_of_equivariant [SMul G X] [SMul G Y] {φ : X → Y}
    (hconj : ∀ g : G, ∀ x : X, φ (g • x) = g • φ x) {K : Set G} (hK : K.Nonempty)
    (V : Set (Set Y)) :
    actionDynSetCover K (coverPreimage φ V) = coverPreimage φ (actionDynSetCover K V) := by
  ext E; rw [mem_actionDynSetCover_of_nonempty hK, mem_coverPreimage_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hAV, rfl⟩
    choose B hBV hB_eq using fun g : K ↦ mem_coverPreimage_iff.mp (hAV g)
    exact ⟨⋂ g : K, (fun y ↦ (g : G) • y) ⁻¹' B g,
      (mem_actionDynSetCover_of_nonempty hK).mpr ⟨B, hBV, rfl⟩, by
        ext x; simp only [Set.mem_preimage, mem_iInter]
        exact forall_congr' fun g ↦ by rw [← hconj g.val x, ← Set.mem_preimage, hB_eq g]⟩
  · rintro ⟨_, hF, rfl⟩; obtain ⟨B, hBV, rfl⟩ := (mem_actionDynSetCover_of_nonempty hK).mp hF
    exact ⟨fun g ↦ φ ⁻¹' B g, fun g ↦ ⟨B g, hBV g, rfl⟩, by
      ext x; simp only [Set.mem_preimage, mem_iInter]
      exact forall_congr' fun g ↦ by rw [hconj g.val x]⟩

/-- Semiconjugacy identity for `subcoverMincard` of `actionDynSetCover`. -/
theorem subcoverMincard_actionDynSetCover_of_equivariant [SMul G X] [SMul G Y] {φ : X → Y}
    (hconj : ∀ g : G, ∀ x : X, φ (g • x) = g • φ x) (S : Set X) (K : Set G) (V : Set (Set Y)) :
    subcoverMincard S (actionDynSetCover K (coverPreimage φ V)) =
      subcoverMincard (φ '' S) (actionDynSetCover K V) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · simp [subcoverMincard_singleton_univ hSne, subcoverMincard_singleton_univ (hSne.image φ)]
  · rw [actionDynSetCover_coverPreimage_of_equivariant hconj hK V, subcoverMincard_coverPreimage]

/-- If `C` covers `Set.univ`, then `actionDynSetCover K C` covers every `S ⊆ X`. -/
theorem IsSetCover.actionDynSetCover_univ [SMul G X] {C : Set (Set X)}
    (hC : IsSetCover Set.univ C) (K : Set G) (S : Set X) :
    IsSetCover S (actionDynSetCover K C) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · rw [actionDynSetCover_empty]; exact isSetCover_singleton_univ S
  · intro x _
    choose A hAC hxA using fun g : K ↦ mem_sUnion.mp (hC (mem_univ ((g : G) • x)))
    exact mem_sUnion.mpr ⟨⋂ g : K, (fun y ↦ (g : G) • y) ⁻¹' A g,
      (mem_actionDynSetCover_of_nonempty hK).mpr ⟨A, hAC, Eq.refl _⟩, mem_iInter.mpr hxA⟩

/-- For finite `K : Set G` and an open cover `C` of `Set.univ`, `actionDynSetCover K C` is an open
cover of every subset `S ⊆ X`. -/
theorem IsOpenCover.actionDynSetCover_univ [TopologicalSpace X] [SMul G X] [ContinuousConstSMul G X]
    {C : Set (Set X)} (hC : IsOpenCover Set.univ C) {K : Set G} (hK : K.Finite) (S : Set X) :
    IsOpenCover S (actionDynSetCover K C) :=
  ⟨fun E hE ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · rw [actionDynSetCover_empty, mem_singleton_iff] at hE; exact hE ▸ isOpen_univ
    · have : Finite K := hK.to_subtype
      obtain ⟨A, hAC, rfl⟩ := (mem_actionDynSetCover_of_nonempty hKne).mp hE
      exact isOpen_iInter_of_finite fun g ↦ (hC.1 (A g) (hAC g)).preimage (continuous_const_smul _),
   hC.2.actionDynSetCover_univ K S⟩

end ActionCovers

section ActionBowenMetrics

variable {G X : Type*} [PseudoMetricSpace X] [SMul G X]

/-- Action Bowen dynamical distance along $K \subseteq G$: equal to $0$ if $K = \emptyset$ or the
orbit distances $\{d(g \cdot x, g \cdot y) \mid g \in K\}$ are unbounded above, and to
$\sup_{g \in K} d(g \cdot x, g \cdot y)$ otherwise. -/
noncomputable def actionBowenDist (K : Set G) (x y : X) : ℝ :=
  let _ := Classical.propDecidable
  if K.Nonempty ∧ BddAbove ((fun g : G ↦ dist (g • x) (g • y)) '' K) then
    sSup ((fun g : G ↦ dist (g • x) (g • y)) '' K)
  else 0

/-- Definitional unfolding of `actionBowenDist`. -/
theorem actionBowenDist_def (K : Set G) (x y : X) :
    let _ := Classical.propDecidable
    actionBowenDist K x y =
      if K.Nonempty ∧ BddAbove ((fun g : G ↦ dist (g • x) (g • y)) '' K) then
        sSup ((fun g : G ↦ dist (g • x) (g • y)) '' K)
      else 0 := rfl

/-- At `K = ∅`, `actionBowenDist ∅ x y = 0`. -/
@[simp, grind =] theorem actionBowenDist_empty (x y : X) :
    actionBowenDist (∅ : Set G) x y = 0 := by
  let _ := Classical.propDecidable; rw [actionBowenDist_def, ite_eq_right (by simp)]

/-- Unfolding `actionBowenDist K x y` when `K` is nonempty and orbit distances are bounded above. -/
theorem actionBowenDist_of_bddAbove {K : Set G} (hK : K.Nonempty) {x y : X}
    (hbdd : BddAbove ((fun g : G ↦ dist (g • x) (g • y)) '' K)) :
    actionBowenDist K x y = sSup ((fun g : G ↦ dist (g • x) (g • y)) '' K) := by
  let _ := Classical.propDecidable; rw [actionBowenDist_def, ite_eq_left ⟨hK, hbdd⟩]

/-- Self-distance under `actionBowenDist` vanishes for every `K : Set G`. -/
@[simp, grind =] theorem actionBowenDist_self (K : Set G) (x : X) :
    actionBowenDist K x x = 0 := by
  let _ := Classical.propDecidable; rw [actionBowenDist_def]; split_ifs with h
  · rw [show (fun g : G ↦ dist (g • x) (g • x)) '' K = {0} by ext; simp [h.1], csSup_singleton]
  · rfl

/-- Symmetry of `actionBowenDist`. -/
theorem actionBowenDist_comm (K : Set G) (x y : X) :
    actionBowenDist K x y = actionBowenDist K y x := by
  let _ := Classical.propDecidable
  simp only [actionBowenDist_def, show (fun g : G ↦ dist (g • x) (g • y)) '' K =
    (fun g : G ↦ dist (g • y) (g • x)) '' K by ext; simp [dist_comm]]

/-- Nonnegativity of `actionBowenDist`. -/
theorem actionBowenDist_nonneg (K : Set G) (x y : X) : 0 ≤ actionBowenDist K x y := by
  let _ := Classical.propDecidable; rw [actionBowenDist_def]; split_ifs with h
  · obtain ⟨g, hg⟩ := h.1; exact dist_nonneg.trans (le_csSup h.2 (mem_image_of_mem _ hg))
  · exact le_rfl

/-- On compact `K : Set G` under a continuous action, orbit distances on `K` are bounded above. -/
theorem bddAbove_dist_smul_of_isCompact [TopologicalSpace G] [ContinuousSMul G X]
    {K : Set G} (hK : IsCompact K) (x y : X) :
    BddAbove ((fun g : G ↦ dist (g • x) (g • y)) '' K) :=
  (hK.image ((continuous_id.smul continuous_const).dist
    (continuous_id.smul continuous_const))).bddAbove

/-- For finite `K : Set G`, orbit distances on `K` are bounded above. -/
theorem bddAbove_dist_smul_of_finite {K : Set G} (hK : K.Finite) (x y : X) :
    BddAbove ((fun g : G ↦ dist (g • x) (g • y)) '' K) := (hK.image _).bddAbove

/-- Pointwise bound `dist (g • x) (g • y) ≤ actionBowenDist K x y` when bounded above. -/
theorem dist_smul_le_actionBowenDist {K : Set G} {g : G} (hg : g ∈ K) {x y : X}
    (hbdd : BddAbove ((fun h : G ↦ dist (h • x) (h • y)) '' K)) :
    dist (g • x) (g • y) ≤ actionBowenDist K x y := by
  rw [actionBowenDist_of_bddAbove ⟨g, hg⟩ hbdd]; exact le_csSup hbdd (mem_image_of_mem _ hg)

/-- Upper-bound characterization `actionBowenDist K x y ≤ r` for `0 ≤ r` when bounded above. -/
theorem actionBowenDist_le_iff_of_bddAbove {K : Set G} {x y : X} {r : ℝ} (hr : 0 ≤ r)
    (hbdd : BddAbove ((fun g : G ↦ dist (g • x) (g • y)) '' K)) :
    actionBowenDist K x y ≤ r ↔ ∀ g ∈ K, dist (g • x) (g • y) ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp [hr]
  · rw [actionBowenDist_of_bddAbove hK hbdd, csSup_le_iff hbdd (hK.image _)]; simp

/-- Triangle inequality for `actionBowenDist` when pairwise orbit distances on `K` are bounded. -/
theorem actionBowenDist_triangle {K : Set G} {x y z : X}
    (hxy : BddAbove ((fun g : G ↦ dist (g • x) (g • y)) '' K))
    (hyz : BddAbove ((fun g : G ↦ dist (g • y) (g • z)) '' K)) :
    actionBowenDist K x z ≤ actionBowenDist K x y + actionBowenDist K y z := by
  have ⟨M₁, hM₁⟩ := hxy; have ⟨M₂, hM₂⟩ := hyz
  have hxz : BddAbove ((fun g : G ↦ dist (g • x) (g • z)) '' K) := ⟨M₁ + M₂, by
    rintro _ ⟨g, hg, rfl⟩
    exact (dist_triangle (g • x) (g • y) (g • z)).trans
      (add_le_add (hM₁ (mem_image_of_mem _ hg)) (hM₂ (mem_image_of_mem _ hg)))⟩
  rw [actionBowenDist_le_iff_of_bddAbove
    (add_nonneg (actionBowenDist_nonneg K x y) (actionBowenDist_nonneg K y z)) hxz]
  exact fun g hg ↦ (dist_triangle (g • x) (g • y) (g • z)).trans
    (add_le_add (dist_smul_le_actionBowenDist hg hxy) (dist_smul_le_actionBowenDist hg hyz))

/-- Open action Bowen ball `{y : X | ∀ g ∈ K, dist (g • y) (g • x) < ε}`. -/
def actionBowenBall (K : Set G) (x : X) (ε : ℝ) : Set X :=
  {y : X | ∀ g ∈ K, dist (g • y) (g • x) < ε}

/-- Definitional unfolding of `actionBowenBall`. -/
theorem actionBowenBall_def (K : Set G) (x : X) (ε : ℝ) :
    actionBowenBall K x ε = {y : X | ∀ g ∈ K, dist (g • y) (g • x) < ε} := rfl

/-- Membership characterization for `actionBowenBall K x ε`. -/
@[simp, grind =] theorem mem_actionBowenBall_iff {K : Set G} {x y : X} {ε : ℝ} :
    y ∈ actionBowenBall K x ε ↔ ∀ g ∈ K, dist (g • y) (g • x) < ε := Iff.rfl

/-- At `K = ∅`, `actionBowenBall ∅ x ε = Set.univ`. -/
@[simp] theorem actionBowenBall_empty (x : X) (ε : ℝ) :
    actionBowenBall (∅ : Set G) x ε = Set.univ := by ext; simp

/-- External `(K, ε)`-spanning predicate for `S ⊆ X`. -/
def IsActionSpanning (S : Set X) (K : Set G) (ε : ℝ) (s : Set X) : Prop :=
  ∀ y ∈ S, ∃ x ∈ s, y ∈ actionBowenBall K x ε

/-- Definitional unfolding of `IsActionSpanning`. -/
theorem isActionSpanning_def (S : Set X) (K : Set G) (ε : ℝ) (s : Set X) :
    IsActionSpanning S K ε s = (∀ y ∈ S, ∃ x ∈ s, y ∈ actionBowenBall K x ε) := rfl

/-- Characterization of `(K, ε)`-spanning sets `IsActionSpanning S K ε s`. -/
@[simp, grind =] theorem isActionSpanning_iff {S : Set X} {K : Set G} {ε : ℝ} {s : Set X} :
    IsActionSpanning S K ε s ↔ ∀ y ∈ S, ∃ x ∈ s, y ∈ actionBowenBall K x ε := Iff.rfl

/-- Minimal cardinality in `ℕ∞` of a finite `(K, ε)`-spanning set for `S` in `X`. -/
noncomputable def actionSpanMincard (S : Set X) (K : Set G) (ε : ℝ) : ℕ∞ :=
  ⨅ (s : Finset X) (_ : IsActionSpanning S K ε s), (s.card : ℕ∞)

/-- Definitional unfolding of `actionSpanMincard`. -/
theorem actionSpanMincard_def (S : Set X) (K : Set G) (ε : ℝ) :
    actionSpanMincard S K ε = ⨅ (s : Finset X) (_ : IsActionSpanning S K ε s), (s.card : ℕ∞) := rfl

/-- Upper bound `actionSpanMincard S K ε ≤ s.card` from any finite `(K, ε)`-spanning set `s`. -/
theorem IsActionSpanning.actionSpanMincard_le_card {S : Set X} {K : Set G} {ε : ℝ} {s : Finset X}
    (hs : IsActionSpanning S K ε s) : actionSpanMincard S K ε ≤ s.card := iInf₂_le s hs

/-- `(K, ε)`-separated predicate for `s ⊆ S`. -/
def IsActionSeparated (S : Set X) (K : Set G) (ε : ℝ) (s : Set X) : Prop :=
  s ⊆ S ∧ s.Pairwise fun x y ↦ ∃ g ∈ K, ε ≤ dist (g • x) (g • y)

/-- Definitional unfolding of `IsActionSeparated`. -/
theorem isActionSeparated_def (S : Set X) (K : Set G) (ε : ℝ) (s : Set X) :
    IsActionSeparated S K ε s =
      (s ⊆ S ∧ s.Pairwise fun x y ↦ ∃ g ∈ K, ε ≤ dist (g • x) (g • y)) := rfl

/-- Characterization of `(K, ε)`-separated subsets `IsActionSeparated S K ε s`. -/
@[simp, grind =] theorem isActionSeparated_iff {S : Set X} {K : Set G} {ε : ℝ} {s : Set X} :
    IsActionSeparated S K ε s ↔
      s ⊆ S ∧ s.Pairwise fun x y ↦ ∃ g ∈ K, ε ≤ dist (g • x) (g • y) := Iff.rfl

/-- Maximal cardinality in `ℕ∞` of a finite `(K, ε)`-separated subset of `S`. -/
noncomputable def actionSepMaxcard (S : Set X) (K : Set G) (ε : ℝ) : ℕ∞ :=
  ⨆ (s : Finset X) (_ : IsActionSeparated S K ε s), (s.card : ℕ∞)

/-- Definitional unfolding of `actionSepMaxcard`. -/
theorem actionSepMaxcard_def (S : Set X) (K : Set G) (ε : ℝ) :
    actionSepMaxcard S K ε = ⨆ (s : Finset X) (_ : IsActionSeparated S K ε s), (s.card : ℕ∞) := rfl

/-- Lower bound `s.card ≤ actionSepMaxcard S K ε` from any finite `(K, ε)`-separated set `s`. -/
theorem IsActionSeparated.card_le_actionSepMaxcard {S : Set X} {K : Set G} {ε : ℝ} {s : Finset X}
    (hs : IsActionSeparated S K ε s) : (s.card : ℕ∞) ≤ actionSepMaxcard S K ε :=
  le_iSup₂ (f := fun (s : Finset X) (_ : IsActionSeparated S K ε s) ↦ (s.card : ℕ∞)) s hs

/-- For nonempty compact `K : Set G` under a continuous action, `(K, ε)`-separation is equivalent
to pairwise `ε ≤ actionBowenDist K x y`. -/
theorem isActionSeparated_iff_actionBowenDist_of_isCompact [TopologicalSpace G]
    [ContinuousSMul G X] {S : Set X} {K : Set G} (hK_ne : K.Nonempty) (hK : IsCompact K) {ε : ℝ}
    {s : Set X} :
    IsActionSeparated S K ε s ↔ s ⊆ S ∧ s.Pairwise fun x y ↦ ε ≤ actionBowenDist K x y := by
  refine and_congr_right' ⟨fun h x hx y hy hne ↦ ?_, fun h x hx y hy hne ↦ ?_⟩
  · obtain ⟨g, hg, hge⟩ := h hx hy hne
    exact hge.trans (dist_smul_le_actionBowenDist hg (bddAbove_dist_smul_of_isCompact hK x y))
  · have hcont : ContinuousOn (fun g : G ↦ dist (g • x) (g • y)) K :=
      (((continuous_id.smul continuous_const).dist
        (continuous_id.smul continuous_const))).continuousOn
    obtain ⟨g, hgK, hgmax⟩ := hK.exists_isMaxOn hK_ne hcont
    refine ⟨g, hgK, (h hx hy hne).trans ?_⟩
    rw [actionBowenDist_of_bddAbove hK_ne (bddAbove_dist_smul_of_isCompact hK x y)]
    exact csSup_le (hK_ne.image _) (by rintro _ ⟨_, hk, rfl⟩; exact hgmax hk)

/-- Spanning-separated inequality `actionSpanMincard S K ε ≤ actionSepMaxcard S K ε` for `0 < ε`. -/
theorem actionSpanMincard_le_actionSepMaxcard (S : Set X) (K : Set G) {ε : ℝ} (hε : 0 < ε) :
    actionSpanMincard S K ε ≤ actionSepMaxcard S K ε := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ((IsActionSpanning.actionSpanMincard_le_card (s := ∅)
      (by simp [IsActionSpanning])).trans (by simp)).trans bot_le
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact (IsActionSpanning.actionSpanMincard_le_card (s := {x₀})
      (fun _ _ ↦ ⟨x₀, Finset.mem_coe.mpr (Finset.mem_singleton_self x₀), by simp⟩)).trans
      (IsActionSeparated.card_le_actionSepMaxcard (s := {x₀})
        ⟨by simpa using hx₀, by rw [Finset.coe_singleton]; exact Set.pairwise_singleton x₀ _⟩)
  rcases eq_top_or_lt_top (actionSepMaxcard S K ε) with htop | hfin; · exact htop ▸ le_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have h_bdda : BddAbove (Finset.card '' {s : Finset X | IsActionSeparated S K ε s}) :=
    ⟨k, fun _ ⟨s, hs, hcard⟩ ↦ by
      rw [← hcard, ← ENat.natCast_le_natCast, hk]; exact hs.card_le_actionSepMaxcard⟩
  obtain ⟨s, hs, hs_max⟩ := Nat.sSup_mem
    (⟨0, ∅, by simp [IsActionSeparated], Finset.card_empty⟩ :
      (Finset.card '' {s : Finset X | IsActionSeparated S K ε s}).Nonempty) h_bdda
  refine (IsActionSpanning.actionSpanMincard_le_card (s := s) fun y hy ↦ ?_).trans
    hs.card_le_actionSepMaxcard
  by_contra! hfar
  have hy_not : y ∉ s := fun hys ↦ by
    have hnot := hfar y hys; rw [mem_actionBowenBall_iff] at hnot; push Not at hnot
    obtain ⟨_, _, hge⟩ := hnot; rw [dist_self] at hge; exact hge.not_gt hε
  have hins : IsActionSeparated S K ε (insert y s : Finset X) := by
    rw [Finset.coe_insert]; refine ⟨Set.insert_subset hy hs.1, fun a ha b hb hab ↦ ?_⟩
    rcases Set.mem_insert_iff.mp ha with rfl | has <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbs
    · exact absurd rfl hab
    · have hnot := hfar b hbs; rw [mem_actionBowenBall_iff] at hnot; push Not at hnot; exact hnot
    · have hnot := hfar a has; rw [mem_actionBowenBall_iff] at hnot; push Not at hnot
      obtain ⟨g, hg, hge⟩ := hnot; exact ⟨g, hg, by rwa [dist_comm]⟩
    · exact hs.2 has hbs hab
  have hle_sup := le_csSup h_bdda ⟨insert y s, hins, rfl⟩
  rw [← hs_max, Finset.card_insert_of_notMem hy_not] at hle_sup; omega

/-- Separated-spanning inequality `actionSepMaxcard S K ε ≤ actionSpanMincard S K (ε / 2)`. -/
theorem actionSepMaxcard_le_actionSpanMincard_half (S : Set X) (K : Set G) (ε : ℝ) :
    actionSepMaxcard S K ε ≤ actionSpanMincard S K (ε / 2) := by
  classical
  refine iSup₂_le fun s hs ↦ le_iInf₂ fun t ht ↦ ?_
  choose φ hφ using fun x : s ↦ show ∃ z : t, x.val ∈ actionBowenBall K z.val (ε / 2) from
    let ⟨z, hzt, hxz⟩ := ht x.val (hs.1 x.property); ⟨⟨z, Finset.mem_coe.mp hzt⟩, hxz⟩
  have hinj : Function.Injective φ := fun x₁ x₂ heq ↦ by
    by_contra hne; obtain ⟨g, hg, hge⟩ := hs.2 x₁.property x₂.property (fun h ↦ hne (Subtype.ext h))
    linarith [dist_triangle_right (g • x₁.val) (g • x₂.val) (g • (φ x₁).val),
      mem_actionBowenBall_iff.mp (hφ x₁) g hg, mem_actionBowenBall_iff.mp (heq ▸ hφ x₂) g hg]
  exact WithTop.coe_le_coe.mpr (by simpa using Fintype.card_le_of_injective φ hinj)

/-- Open-ball comparison along `(ε / 2)`-balls. -/
theorem actionSpanMincard_le_subcoverMincard_balls (S : Set X) {K : Set G} (hK : K.Nonempty)
    (ε : ℝ) :
    actionSpanMincard S K ε ≤
      subcoverMincard S (actionDynSetCover K (Set.range fun z : X ↦ Metric.ball z (ε / 2))) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · exact ((IsActionSpanning.actionSpanMincard_le_card (s := ∅)
      (by simp [IsActionSpanning])).trans (by simp)).trans bot_le
  have : Nonempty X := ⟨x₀⟩
  rcases eq_top_or_lt_top (subcoverMincard S
    (actionDynSetCover K (Set.range fun z : X ↦ Metric.ball z (ε / 2)))) with htop | hfin
  · exact htop ▸ le_top
  obtain ⟨C_sub, hC_sub, hC_cov, hC_card⟩ := (subcoverMincard_finite_iff _ _).mp hfin
  let C' : Finset (Set X) := {B ∈ C_sub | (S ∩ B).Nonempty}
  have h_pt : ∀ B ∈ C', ∃ x : X, B ⊆ actionBowenBall K x ε := fun B hBC' ↦ by
    obtain ⟨hBC, x, _, hxB⟩ := Finset.mem_filter.mp hBC'
    obtain ⟨A, hAW, rfl⟩ := (mem_actionDynSetCover_of_nonempty hK).mp (hC_sub hBC)
    choose z hz_eq using fun g : K ↦ mem_range.mp (hAW g)
    refine ⟨x, fun y hyB ↦ mem_actionBowenBall_iff.mpr fun g hg ↦ ?_⟩
    simp only [mem_iInter, Set.mem_preimage] at hyB hxB
    linarith [dist_triangle_right (g • y) (g • x) (z ⟨g, hg⟩),
      Metric.mem_ball.mp (hz_eq ⟨g, hg⟩ ▸ hyB ⟨g, hg⟩),
      Metric.mem_ball.mp (hz_eq ⟨g, hg⟩ ▸ hxB ⟨g, hg⟩)]
  choose! f hf using h_pt
  refine (IsActionSpanning.actionSpanMincard_le_card (s := C'.image f) fun y hyS ↦ ?_).trans
    ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans
      ((WithTop.coe_le_coe.mpr (Finset.card_filter_le _ _)).trans_eq hC_card))
  obtain ⟨B, hBC, hyB⟩ := mem_iUnion₂.mp (hC_cov hyS)
  exact ⟨f B, Finset.mem_coe.mpr (Finset.mem_image_of_mem f
    (Finset.mem_filter.mpr ⟨hBC, ⟨y, hyS, hyB⟩⟩)),
    hf B (Finset.mem_filter.mpr ⟨hBC, ⟨y, hyS, hyB⟩⟩) hyB⟩

/-- Lebesgue-number comparison on a compact pseudometric space `X`. -/
theorem exists_pos_subcoverMincard_actionDynSetCover_le_actionSpanMincard [CompactSpace X]
    {V : Set (Set X)} (hV : IsOpenCover (Set.univ : Set X) V) :
    ∃ ε > 0, ∀ K : Set G,
      subcoverMincard (Set.univ : Set X) (actionDynSetCover K V) ≤
        actionSpanMincard (Set.univ : Set X) K ε := by
  classical
  rcases isEmpty_or_nonempty X with hX | hXne
  · exact ⟨1, zero_lt_one, fun _ ↦
      by rw [Set.univ_eq_empty_iff.mpr hX, subcoverMincard_empty]; exact bot_le⟩
  have : Nonempty X := hXne; obtain ⟨x₀⟩ := hXne
  obtain ⟨δ, hδ_pos, hδ_leb⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ hV.1 hV.2
  refine ⟨δ, hδ_pos, fun K ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [actionDynSetCover_empty, subcoverMincard_singleton_univ Set.univ_nonempty]
    refine le_iInf₂ fun s hs ↦ ?_; obtain ⟨x, hx, _⟩ := hs x₀ (mem_univ x₀)
    exact WithTop.coe_le_coe.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_coe.mp hx⟩)
  refine le_iInf₂ fun s hs ↦ ?_
  have h_ball : ∀ x ∈ s, ∃ E ∈ actionDynSetCover K V, actionBowenBall K x δ ⊆ E := fun x _ ↦ by
    choose A hAV hA_sub using fun g : K ↦ hδ_leb ((g : G) • x) (mem_univ _)
    exact ⟨⋂ g : K, (fun y ↦ (g : G) • y) ⁻¹' A g,
      (mem_actionDynSetCover_of_nonempty hKne).mpr ⟨A, hAV, Eq.refl _⟩, fun y hy ↦
        mem_iInter.mpr fun g ↦ hA_sub g (Metric.mem_ball.mpr
          (mem_actionBowenBall_iff.mp hy g.val g.property))⟩
  choose! f hf_mem hf_sub using h_ball
  exact (subcoverMincard_le_card (G := s.image f)
    (fun E hE ↦ by rcases Finset.mem_image.mp hE with ⟨x, hxs, rfl⟩; exact hf_mem x hxs)
    fun y hy ↦ let ⟨x, hxs, hyx⟩ := hs y hy
      mem_iUnion₂.mpr ⟨f x, Finset.mem_image_of_mem f (Finset.mem_coe.mp hxs),
        hf_sub x (Finset.mem_coe.mp hxs) hyx⟩).trans
    (WithTop.coe_le_coe.mpr Finset.card_image_le)

end ActionBowenMetrics

section ActionEntropyAndLatticeDescent

/-- Normalized exponential growth rate in `EReal` of `u : ℕ → ℝ≥0∞` against `μ (F n)`, guarding
`μ (F n) = 0` or `μ (F n) = ⊤` with `⊥`. -/
noncomputable def foelnerExpGrowthSup {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (F : ℕ → Set G) (u : ℕ → ℝ≥0∞) : EReal :=
  limsup (fun n : ℕ ↦ if μ (F n) = 0 ∨ μ (F n) = ⊤ then (⊥ : EReal)
    else ENNReal.log (u n) / ((μ (F n)).toReal : EReal)) atTop

/-- Definitional unfolding of `foelnerExpGrowthSup`. -/
theorem foelnerExpGrowthSup_def {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (F : ℕ → Set G) (u : ℕ → ℝ≥0∞) :
    foelnerExpGrowthSup μ F u = limsup (fun n : ℕ ↦ if μ (F n) = 0 ∨ μ (F n) = ⊤ then (⊥ : EReal)
      else ENNReal.log (u n) / ((μ (F n)).toReal : EReal)) atTop := rfl

/-- Monotonicity of `foelnerExpGrowthSup` under `u ≤ᶠ[atTop] v`. -/
theorem foelnerExpGrowthSup_eventually_mono {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {F : ℕ → Set G} {u v : ℕ → ℝ≥0∞} (hle : u ≤ᶠ[atTop] v) :
    foelnerExpGrowthSup μ F u ≤ foelnerExpGrowthSup μ F v :=
  limsup_le_limsup <| hle.mono fun _ hn ↦ by
    split_ifs; exacts [le_rfl, monotone_div_right_of_nonneg
      (EReal.coe_nonneg.mpr ENNReal.toReal_nonneg) (ENNReal.log_monotone hn)]

/-- Open-cover entropy `H_G(S, U; μ, F)` of a single cover `U` along `F : ℕ → Set G`. -/
noncomputable def actionCoverEntropyOf {G X : Type*} [MeasurableSpace G] [SMul G X]
    (μ : Measure G) (F : ℕ → Set G) (S : Set X) (U : Set (Set X)) : EReal :=
  foelnerExpGrowthSup μ F fun n ↦ (subcoverMincard S (actionDynSetCover (F n) U)).toENNReal

/-- Definitional unfolding of `actionCoverEntropyOf`. -/
theorem actionCoverEntropyOf_def {G X : Type*} [MeasurableSpace G] [SMul G X]
    (μ : Measure G) (F : ℕ → Set G) (S : Set X) (U : Set (Set X)) :
    actionCoverEntropyOf μ F S U = foelnerExpGrowthSup μ F
      fun n ↦ (subcoverMincard S (actionDynSetCover (F n) U)).toENNReal := rfl

/-- Open-cover topological entropy `h_{\mathrm{cov}}(G, S; μ, F)` along `F : ℕ → Set G`. -/
noncomputable def actionCoverEntropy {G X : Type*} [MeasurableSpace G] [TopologicalSpace X]
    [SMul G X] (μ : Measure G) (F : ℕ → Set G) (S : Set X) : EReal :=
  ⨆ (U : Set (Set X)) (_ : IsOpenCover S U), actionCoverEntropyOf μ F S U

/-- Definitional unfolding of `actionCoverEntropy`. -/
theorem actionCoverEntropy_def {G X : Type*} [MeasurableSpace G] [TopologicalSpace X]
    [SMul G X] (μ : Measure G) (F : ℕ → Set G) (S : Set X) :
    actionCoverEntropy μ F S =
      ⨆ (U : Set (Set X)) (_ : IsOpenCover S U), actionCoverEntropyOf μ F S U := rfl

/-- Metric topological entropy `h_{\mathrm{met}}(G, S; μ, F)` along `F : ℕ → Set G`. -/
noncomputable def actionMetricEntropy {G X : Type*} [MeasurableSpace G] [PseudoMetricSpace X]
    [SMul G X] (μ : Measure G) (F : ℕ → Set G) (S : Set X) : EReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε), foelnerExpGrowthSup μ F fun n ↦ (actionSepMaxcard S (F n) ε).toENNReal

/-- Definitional unfolding of `actionMetricEntropy`. -/
theorem actionMetricEntropy_def {G X : Type*} [MeasurableSpace G] [PseudoMetricSpace X]
    [SMul G X] (μ : Measure G) (F : ℕ → Set G) (S : Set X) :
    actionMetricEntropy μ F S = ⨆ (ε : ℝ) (_ : 0 < ε),
      foelnerExpGrowthSup μ F fun n ↦ (actionSepMaxcard S (F n) ε).toENNReal := rfl

/-- Spanning-set formula for `actionMetricEntropy`. -/
theorem actionMetricEntropy_eq_iSup_span {G X : Type*} [MeasurableSpace G] [PseudoMetricSpace X]
    [SMul G X] (μ : Measure G) (F : ℕ → Set G) (S : Set X) :
    actionMetricEntropy μ F S = ⨆ (ε : ℝ) (_ : 0 < ε),
      foelnerExpGrowthSup μ F fun n ↦ (actionSpanMincard S (F n) ε).toENNReal :=
  le_antisymm
    (iSup₂_le fun ε hε ↦ le_iSup₂_of_le (ε / 2) (half_pos hε) <|
      foelnerExpGrowthSup_eventually_mono <| Eventually.of_forall fun n ↦
        ENat.toENNReal_mono (actionSepMaxcard_le_actionSpanMincard_half S (F n) ε))
    (iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε <|
      foelnerExpGrowthSup_eventually_mono <| Eventually.of_forall fun n ↦
        ENat.toENNReal_mono (actionSpanMincard_le_actionSepMaxcard S (F n) hε))

/-- On any pseudometric space `X`, `actionMetricEntropy ≤ actionCoverEntropy` when `F n` is
eventually nonempty. -/
theorem actionMetricEntropy_le_actionCoverEntropy {G X : Type*} [MeasurableSpace G]
    [PseudoMetricSpace X] [SMul G X] (μ : Measure G) {F : ℕ → Set G}
    (hFne : ∀ᶠ n in atTop, (F n).Nonempty) (S : Set X) :
    actionMetricEntropy μ F S ≤ actionCoverEntropy μ F S := by
  rw [actionMetricEntropy_eq_iSup_span, actionCoverEntropy_def]
  refine iSup₂_le fun ε hε ↦ ?_
  have hW : IsOpenCover S (Set.range fun z : X ↦ Metric.ball z (ε / 2)) :=
    ⟨by rintro _ ⟨z, rfl⟩; exact Metric.isOpen_ball,
     fun x _ ↦ mem_sUnion.mpr ⟨Metric.ball x (ε / 2), ⟨x, rfl⟩, Metric.mem_ball_self (half_pos hε)⟩⟩
  exact (foelnerExpGrowthSup_eventually_mono (hFne.mono fun n hn ↦
    ENat.toENNReal_mono (actionSpanMincard_le_subcoverMincard_balls S hn ε))).trans <|
    le_iSup₂ (f := fun (U : Set (Set X)) (_ : IsOpenCover S U) ↦ actionCoverEntropyOf μ F S U) _ hW

/-- Bowen–Dinaburg equivalence for group actions on compact pseudometric spaces. -/
theorem actionCoverEntropy_eq_actionMetricEntropy {G X : Type*} [MeasurableSpace G]
    [PseudoMetricSpace X] [CompactSpace X] [SMul G X] (μ : Measure G) {F : ℕ → Set G}
    (hFne : ∀ᶠ n in atTop, (F n).Nonempty) :
    actionCoverEntropy μ F (Set.univ : Set X) = actionMetricEntropy μ F (Set.univ : Set X) := by
  refine le_antisymm ?_ (actionMetricEntropy_le_actionCoverEntropy μ hFne Set.univ)
  rw [actionCoverEntropy_def, actionMetricEntropy_eq_iSup_span]
  refine iSup₂_le fun _ hV ↦ ?_
  obtain ⟨ε, hε, hle⟩ :=
    exists_pos_subcoverMincard_actionDynSetCover_le_actionSpanMincard (G := G) hV
  exact (foelnerExpGrowthSup_eventually_mono (Eventually.of_forall fun n ↦
    ENat.toENNReal_mono (hle (F n)))).trans <| le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦
      foelnerExpGrowthSup μ F fun n ↦ (actionSpanMincard Set.univ (F n) ε).toENNReal) ε hε

/-- Semiconjugacy monotonicity for `actionCoverEntropy`. -/
theorem actionCoverEntropy_image_le_of_equivariant {G X Y : Type*} [MeasurableSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] (μ : Measure G)
    (F : ℕ → Set G) {φ : X → Y} (hφ : Continuous φ)
    (hconj : ∀ g : G, ∀ x : X, φ (g • x) = g • φ x) (S : Set X) :
    actionCoverEntropy μ F (φ '' S) ≤ actionCoverEntropy μ F S :=
  iSup₂_le fun V hV ↦
    (by simp only [actionCoverEntropyOf_def,
        subcoverMincard_actionDynSetCover_of_equivariant hconj] :
      actionCoverEntropyOf μ F S (coverPreimage φ V) = actionCoverEntropyOf μ F (φ '' S) V) ▸
    le_iSup₂ (f := fun (U : Set (Set X)) (_ : IsOpenCover S U) ↦ actionCoverEntropyOf μ F S U)
      (coverPreimage φ V) (hV.coverPreimage hφ)

/-- Conjugacy invariance of `actionCoverEntropy` under an equivariant homeomorphism `φ : X ≃ₜ Y`. -/
theorem actionCoverEntropy_image_homeomorph {G X Y : Type*} [MeasurableSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] (μ : Measure G)
    (F : ℕ → Set G) (φ : X ≃ₜ Y) (hconj : ∀ g : G, ∀ x : X, φ (g • x) = g • φ x) (S : Set X) :
    actionCoverEntropy μ F (φ '' S) = actionCoverEntropy μ F S :=
  le_antisymm (actionCoverEntropy_image_le_of_equivariant μ F φ.continuous hconj S) <| by
    have hconj_symm : ∀ g : G, ∀ y : Y, φ.symm (g • y) = g • φ.symm y := fun g y ↦
      φ.injective <| by rw [φ.apply_symm_apply, hconj g (φ.symm y), φ.apply_symm_apply]
    simpa [show φ.symm '' (φ '' S) = S by ext; simp] using
      actionCoverEntropy_image_le_of_equivariant μ F φ.symm.continuous hconj_symm (φ '' S)

/-- Full-space conjugacy invariance of `actionCoverEntropy`. -/
theorem actionCoverEntropy_univ_homeomorph {G X Y : Type*} [MeasurableSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] (μ : Measure G)
    (F : ℕ → Set G) (φ : X ≃ₜ Y) (hconj : ∀ g : G, ∀ x : X, φ (g • x) = g • φ x) :
    actionCoverEntropy μ F (Set.univ : Set Y) = actionCoverEntropy μ F (Set.univ : Set X) := by
  simpa [Set.image_univ, φ.surjective.range_eq] using
    actionCoverEntropy_image_homeomorph μ F φ hconj Set.univ

/-- Full-space conjugacy invariance of `actionMetricEntropy` on compact pseudometric spaces. -/
theorem actionMetricEntropy_univ_homeomorph {G X Y : Type*} [MeasurableSpace G]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [CompactSpace X] [SMul G X] [SMul G Y]
    (μ : Measure G) {F : ℕ → Set G} (hFne : ∀ᶠ n in atTop, (F n).Nonempty)
    (φ : X ≃ₜ Y) (hconj : ∀ g : G, ∀ x : X, φ (g • x) = g • φ x) :
    actionMetricEntropy μ F (Set.univ : Set Y) = actionMetricEntropy μ F (Set.univ : Set X) := by
  have : CompactSpace Y := φ.compactSpace
  rw [← actionCoverEntropy_eq_actionMetricEntropy μ hFne,
    ← actionCoverEntropy_eq_actionMetricEntropy μ hFne]
  exact actionCoverEntropy_univ_homeomorph μ F φ hconj

/-- Product-cover refinement: if `W` refines `actionDynSetCover C U`, then `actionDynSetCover T W`
refines `actionDynSetCover (C * T) U`. -/
theorem isCoverRefinement_actionDynSetCover_mul_of_refinement {G X : Type*}
    [Group G] [MulAction G X] {C T : Set G} {U W : Set (Set X)}
    (hW : IsCoverRefinement W (actionDynSetCover C U)) :
    IsCoverRefinement (actionDynSetCover T W) (actionDynSetCover (C * T) U) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · rw [empty_mul, actionDynSetCover_empty]
    exact fun E _ ↦ ⟨Set.univ, mem_singleton _, subset_univ E⟩
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · rw [mul_empty, actionDynSetCover_empty, actionDynSetCover_empty]
  intro E hE; obtain ⟨A, hAW, rfl⟩ := (mem_actionDynSetCover_of_nonempty hTne).mp hE
  choose B hBU hA_sub using fun t : T ↦ show ∃ B : C → Set X, (∀ c : C, B c ∈ U) ∧
      A t ⊆ ⋂ c : C, (fun y ↦ (c : G) • y) ⁻¹' B c from
    let ⟨_, hEt, hsub⟩ := hW (A t) (hAW t)
    let ⟨B, hBU, hEt_eq⟩ := (mem_actionDynSetCover_of_nonempty hCne).mp hEt; ⟨B, hBU, hEt_eq ▸ hsub⟩
  choose c_of t_of hct_eq using fun g : ↥(C * T) ↦ show ∃ (c : C) (t : T),
      (c : G) * (t : G) = g.val from
    let ⟨c, hc, t, ht, hct⟩ := Set.mem_mul.mp g.property; ⟨⟨c, hc⟩, ⟨t, ht⟩, hct⟩
  refine ⟨⋂ g : ↥(C * T), (fun x : X ↦ (g : G) • x) ⁻¹' B (t_of g) (c_of g),
    (mem_actionDynSetCover_of_nonempty (hCne.mul hTne)).mpr
      ⟨fun g ↦ B (t_of g) (c_of g), fun g ↦ hBU (t_of g) (c_of g), Eq.refl _⟩, fun x hx ↦
    mem_iInter.mpr fun g ↦ by
      simp only [Set.mem_preimage, ← hct_eq g, mul_smul]
      exact (mem_iInter.mp (hA_sub (t_of g) ((mem_iInter.mp hx) (t_of g)))) (c_of g)⟩

/-- **Uniform-lattice single-cover entropy comparison (`[Hauser2020, Thm 5.2]`)**: if `C ⊆ K` with
`IsCompact K`, `0 < μ C < ⊤`, `F n ⊆ C * (F'' n)` eventually, and `#(F'' n) / (μ (F n)).toReal →
1 / (μ C).toReal`, then every open cover `U` of `X` admits an open cover `W` of `X` with
`actionCoverEntropyOf μ F Set.univ U ≤ (1 / (μ C).toReal) *`
`actionCoverEntropyOf count F'' univ W`. -/
theorem exists_openCover_le_mul_actionCoverEntropyOf_lattice {G X : Type*}
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X]
    {μ : Measure G} {C K : Set G} (hCK : C ⊆ K) (hK : IsCompact K)
    (hC_pos : 0 < μ C) (hC_top : μ C < ⊤)
    {F : ℕ → Set G} (hF_pos : ∀ᶠ n in atTop, 0 < μ (F n)) (hF_top : ∀ᶠ n in atTop, μ (F n) < ⊤)
    {L : Subgroup G} [MeasurableSpace L] [MeasurableSingletonClass L] {F'' : ℕ → Finset L}
    (hcov : ∀ᶠ n in atTop, F n ⊆ C * ((Subtype.val : L → G) '' (F'' n : Set L)))
    (hratio : Tendsto (fun n : ℕ ↦ ((F'' n).card : ℝ) / (μ (F n)).toReal)
      atTop (𝓝 (1 / (μ C).toReal)))
    {U : Set (Set X)} (hU : IsOpenCover (Set.univ : Set X) U) :
    ∃ W : Set (Set X), IsOpenCover (Set.univ : Set X) W ∧
      actionCoverEntropyOf μ F Set.univ U ≤ ((1 / (μ C).toReal : ℝ) : EReal) *
        actionCoverEntropyOf (Measure.count : Measure L) (fun n ↦ (F'' n : Set L)) Set.univ W := by
  classical
  have hKU_cov : ∀ x : X, ∃ Wx : Set X, IsOpen Wx ∧ x ∈ Wx ∧
      ∃ E ∈ actionDynSetCover K U, Wx ⊆ E := fun x ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨Set.univ, isOpen_univ, mem_univ x, Set.univ, by simp, Subset.rfl⟩
    choose V_g W_g A_g hV_open hk_V hW_open hx_W hA_U hVW_sub using fun k : K ↦
      show ∃ (Vk : Set G) (Wk Ak : Set X), IsOpen Vk ∧ k.val ∈ Vk ∧ IsOpen Wk ∧ x ∈ Wk ∧ Ak ∈ U ∧
          ∀ g ∈ Vk, ∀ y ∈ Wk, g • y ∈ Ak from by
        obtain ⟨Ak, hAkU, hkx⟩ := mem_sUnion.mp (hU.2 (mem_univ (k.val • x)))
        obtain ⟨Vk, Wk, hVk, hWk, hkV, hxW, hsub⟩ :=
          isOpen_prod_iff.mp ((hU.1 Ak hAkU).preimage continuous_smul) k.val x hkx
        exact ⟨Vk, Wk, Ak, hVk, hkV, hWk, hxW, hAkU, fun g hg y hy ↦ hsub (mk_mem_prod hg hy)⟩
    obtain ⟨t, ht_cov⟩ :=
      hK.elim_finite_subcover V_g hV_open fun g hg ↦ mem_iUnion.mpr ⟨⟨g, hg⟩, hk_V ⟨g, hg⟩⟩
    choose κ hκ_t hκ_V using fun g : K ↦ show ∃ k : K, k ∈ t ∧ g.val ∈ V_g k from
      let ⟨k, hkt, hgk⟩ := mem_iUnion₂.mp (ht_cov g.property); ⟨k, hkt, hgk⟩
    exact ⟨⋂ k ∈ t, W_g k, isOpen_biInter_finset fun k _ ↦ hW_open k,
      mem_iInter₂.mpr fun k _ ↦ hx_W k, ⋂ g : K, (fun y ↦ (g : G) • y) ⁻¹' A_g (κ g),
      (mem_actionDynSetCover_of_nonempty hKne).mpr ⟨_, fun g ↦ hA_U (κ g), rfl⟩,
      fun y hy ↦ mem_iInter.mpr fun g ↦
        hVW_sub (κ g) g.val (hκ_V g) y ((mem_iInter₂.mp hy) (κ g) (hκ_t g))⟩
  choose Wx hWx_open hx_Wx Ex hEx_mem hWx_sub using hKU_cov
  refine ⟨Set.range Wx, ⟨by rintro _ ⟨x, rfl⟩; exact hWx_open x,
    fun x _ ↦ mem_sUnion.mpr ⟨Wx x, ⟨x, rfl⟩, hx_Wx x⟩⟩, ?_⟩
  have hW_ref : IsCoverRefinement (Set.range Wx) (actionDynSetCover C U) :=
    IsCoverRefinement.trans (by rintro _ ⟨x, rfl⟩; exact ⟨Ex x, hEx_mem x, hWx_sub x⟩)
      (isCoverRefinement_actionDynSetCover_of_subset hCK U)
  have hratio_pos : 0 < 1 / (μ C).toReal :=
    one_div_pos.mpr (ENNReal.toReal_pos hC_pos.ne' hC_top.ne)
  rcases isEmpty_or_nonempty X with hX | _
  · have hev : (fun n : ℕ ↦ if μ (F n) = 0 ∨ μ (F n) = ⊤ then (⊥ : EReal)
        else ENNReal.log (subcoverMincard (Set.univ : Set X)
          (actionDynSetCover (F n) U)).toENNReal / ((μ (F n)).toReal : EReal)) = fun _ ↦ ⊥ :=
      funext fun n ↦ by
        split_ifs with h0; · rfl
        rw [Set.univ_eq_empty_iff.mpr hX, subcoverMincard_empty, ENat.toENNReal_zero,
          ENNReal.log_zero, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr
            (ENNReal.toReal_pos (not_or.mp h0).1 (not_or.mp h0).2)) (EReal.coe_ne_top _)]
    rw [actionCoverEntropyOf_def, foelnerExpGrowthSup_def, hev, limsup_const]; exact bot_le
  have hsub_le : ∀ᶠ n in atTop,
      subcoverMincard (Set.univ : Set X) (actionDynSetCover (F n) U) ≤
        subcoverMincard (Set.univ : Set X) (actionDynSetCover (F'' n : Set L) (Set.range Wx)) :=
    hcov.mono fun n hn ↦ by
      rw [actionDynSetCover_subgroup L (F'' n : Set L) (Set.range Wx)]
      exact (subcoverMincard_actionDynSetCover_mono Set.univ hn U).trans
        ((isCoverRefinement_actionDynSetCover_mul_of_refinement hW_ref).subcoverMincard_le Set.univ)
  have hcard_pos : ∀ᶠ n in atTop, 0 < (F'' n).card :=
    (hratio.eventually (lt_mem_nhds hratio_pos)).mono fun n hn ↦
      Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  by_cases hL_top : actionCoverEntropyOf (Measure.count : Measure L)
      (fun n ↦ (F'' n : Set L)) Set.univ (Set.range Wx) = ⊤
  · rw [hL_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hratio_pos)]; exact le_top
  have hL_nonneg : 0 ≤ actionCoverEntropyOf (Measure.count : Measure L)
      (fun n ↦ (F'' n : Set L)) Set.univ (Set.range Wx) := by
    refine le_limsup_of_frequently_le (hcard_pos.mono fun n hn ↦ ?_).frequently
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [Measure.count_apply_finset]; simp [hn.ne'])]
    exact EReal.div_nonneg (ENNReal.zero_le_log_iff.mpr
      (by simpa using ENat.toENNReal_mono (one_le_subcoverMincard_iff.mpr Set.univ_nonempty)))
      (EReal.coe_nonneg.mpr ENNReal.toReal_nonneg)
  lift actionCoverEntropyOf (Measure.count : Measure L)
      (fun n ↦ (F'' n : Set L)) Set.univ (Set.range Wx)
    to ℝ using ⟨hL_top, (ne_of_lt (lt_of_lt_of_le EReal.bot_lt_zero hL_nonneg)).symm⟩ with rL hrL
  suffices h_eps : ∀ δ : ℝ, 0 < δ → actionCoverEntropyOf μ F Set.univ U ≤
      (((1 / (μ C).toReal + δ) * (rL + δ) : ℝ) : EReal) by
    have hlim : Tendsto (fun δ : ℝ ↦ (((1 / (μ C).toReal + δ) * (rL + δ) : ℝ) : EReal))
        (𝓝[>] 0) (𝓝 (((1 / (μ C).toReal * rL : ℝ) : EReal))) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
        (by simpa using (((by fun_prop : Continuous fun δ : ℝ ↦
          (1 / (μ C).toReal + δ) * (rL + δ)).tendsto' 0 _ (by ring)).mono_left nhdsWithin_le_nhds))
    simpa [EReal.coe_mul] using
      ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr (Eventually.of_forall h_eps))
  intro δ hδ
  have hrL_lt : (rL : EReal) < ((rL + δ : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [hrL, actionCoverEntropyOf_def, foelnerExpGrowthSup_def] at hrL_lt
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hF_pos, hF_top, hsub_le, hcard_pos, eventually_lt_of_limsup_lt hrL_lt,
    hratio.eventually (gt_mem_nhds (by linarith : 1 / (μ C).toReal < 1 / (μ C).toReal + δ))]
    with n hFn_pos hFn_top hsub hn_card hn_L hn_rat
  have hcnt : (Measure.count : Measure L) (F'' n : Set L) = (F'' n).card :=
    Measure.count_apply_finset (F'' n)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [hFn_pos.ne', hFn_top.ne])]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hcnt]; simp [hn_card.ne']),
    hcnt, ENNReal.toReal_natCast] at hn_L
  have hmul := (EReal.div_lt_iff (EReal.coe_pos.mpr (by exact_mod_cast hn_card))
    (EReal.coe_ne_top _)).mp hn_L
  rw [← EReal.coe_mul, mul_comm] at hmul
  exact (show ENNReal.log (subcoverMincard (Set.univ : Set X)
      (actionDynSetCover (F n) U)).toENNReal / ((μ (F n)).toReal : EReal) ≤
      ((((F'' n).card : ℝ) * (rL + δ) / (μ (F n)).toReal : ℝ) : EReal) by
    rw [EReal.coe_div]
    exact monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr ENNReal.toReal_nonneg)
      ((ENNReal.log_monotone (ENat.toENNReal_mono hsub)).trans hmul.le)).trans
    (EReal.coe_le_coe_iff.mpr (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hn_rat.le (by linarith [EReal.coe_nonneg.mp hL_nonneg])))

/-- **Uniform-lattice topological entropy descent (`[Hauser2020, Thm 5.2]`)**. -/
theorem actionCoverEntropy_le_mul_lattice {G X : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {μ : Measure G} {C K : Set G} (hCK : C ⊆ K) (hK : IsCompact K) (hC_pos : 0 < μ C)
    (hC_top : μ C < ⊤) {F : ℕ → Set G} (hF_pos : ∀ᶠ n in atTop, 0 < μ (F n))
    (hF_top : ∀ᶠ n in atTop, μ (F n) < ⊤) {L : Subgroup G} [MeasurableSpace L]
    [MeasurableSingletonClass L] {F'' : ℕ → Finset L}
    (hcov : ∀ᶠ n in atTop, F n ⊆ C * ((Subtype.val : L → G) '' (F'' n : Set L)))
    (hratio : Tendsto (fun n : ℕ ↦ ((F'' n).card : ℝ) / (μ (F n)).toReal)
      atTop (𝓝 (1 / (μ C).toReal))) :
    actionCoverEntropy μ F (Set.univ : Set X) ≤ ((1 / (μ C).toReal : ℝ) : EReal) *
      actionCoverEntropy (Measure.count : Measure L) (fun n ↦ (F'' n : Set L)) (Set.univ : Set X) :=
  iSup₂_le fun _ hU ↦
    let ⟨W, hW, hle⟩ := (exists_openCover_le_mul_actionCoverEntropyOf_lattice
      hCK hK hC_pos hC_top hF_pos hF_top hcov hratio hU)
    hle.trans (mul_le_mul_of_nonneg_left (le_iSup₂ (f := fun (V : Set (Set X))
      (_ : IsOpenCover Set.univ V) ↦ actionCoverEntropyOf (Measure.count : Measure L)
        (fun n ↦ (F'' n : Set L)) Set.univ V) W hW) (EReal.coe_nonneg.mpr (by positivity)))

/-- Positivity transfer of open-cover topological entropy from `(X, G)` to a uniform lattice
`(X, L)` along an induced Følner sequence `F''` (`[Hauser2020, Thm 5.2]`). -/
theorem actionCoverEntropy_lattice_pos_of_pos {G X : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {μ : Measure G} {C K : Set G} (hCK : C ⊆ K) (hK : IsCompact K) (hC_pos : 0 < μ C)
    (hC_top : μ C < ⊤) {F : ℕ → Set G} (hF_pos : ∀ᶠ n in atTop, 0 < μ (F n))
    (hF_top : ∀ᶠ n in atTop, μ (F n) < ⊤) {L : Subgroup G} [MeasurableSpace L]
    [MeasurableSingletonClass L] {F'' : ℕ → Finset L}
    (hcov : ∀ᶠ n in atTop, F n ⊆ C * ((Subtype.val : L → G) '' (F'' n : Set L)))
    (hratio : Tendsto (fun n : ℕ ↦ ((F'' n).card : ℝ) / (μ (F n)).toReal)
      atTop (𝓝 (1 / (μ C).toReal)))
    (hpos : 0 < actionCoverEntropy μ F (Set.univ : Set X)) :
    0 < actionCoverEntropy (Measure.count : Measure L)
      (fun n ↦ (F'' n : Set L)) (Set.univ : Set X) := by
  by_contra! hnonpos
  exact ((hpos.trans_le (actionCoverEntropy_le_mul_lattice hCK hK hC_pos hC_top hF_pos hF_top hcov
    hratio)).trans_le (mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (by positivity))
      hnonpos)).false

end ActionEntropyAndLatticeDescent

section IndependenceAndKerrLi

/-- Independence set `IsIndependenceSet A₀ A₁ J` (`[KerrLi2016, Def 8.7]`): for every nonempty
finite subset `I : Finset G` with `(I : Set G) ⊆ J` and every boolean pattern `s : I → Bool`, there
exists `x : X` such that `(g : G) • x ∈ A₁` when `s g = true` and `(g : G) • x ∈ A₀` when
`s g = false`. -/
def IsIndependenceSet {G X : Type*} [SMul G X] (A₀ A₁ : Set X) (J : Set G) : Prop :=
  ∀ ⦃I : Finset G⦄, I.Nonempty → (I : Set G) ⊆ J → ∀ s : I → Bool,
    ∃ x : X, ∀ g : I, (g : G) • x ∈ if s g then A₁ else A₀

/-- Definitional unfolding of `IsIndependenceSet`. -/
theorem isIndependenceSet_def {G X : Type*} [SMul G X] (A₀ A₁ : Set X) (J : Set G) :
    IsIndependenceSet A₀ A₁ J = (∀ ⦃I : Finset G⦄, I.Nonempty → (I : Set G) ⊆ J →
      ∀ s : I → Bool, ∃ x : X, ∀ g : I, (g : G) • x ∈ if s g then A₁ else A₀) := rfl

/-- Characterization of `IsIndependenceSet A₀ A₁ J`. -/
@[grind =] theorem isIndependenceSet_iff {G X : Type*} [SMul G X]
    {A₀ A₁ : Set X} {J : Set G} :
    IsIndependenceSet A₀ A₁ J ↔ ∀ ⦃I : Finset G⦄, I.Nonempty → (I : Set G) ⊆ J →
      ∀ s : I → Bool, ∃ x : X, ∀ g : I, (g : G) • x ∈ if s g then A₁ else A₀ := Iff.rfl

/-- The empty set `∅` is vacuous-trivially an independence set for every pair `(A₀, A₁)`. -/
@[simp] theorem isIndependenceSet_empty {G X : Type*} [SMul G X] (A₀ A₁ : Set X) :
    IsIndependenceSet A₀ A₁ (∅ : Set G) := fun _ hne hsub _ ↦
  let ⟨_, hg⟩ := hne; False.elim (hsub hg)

/-- Subset monotonicity of `IsIndependenceSet`: if `J' ⊆ J` and `J` is an independence set, then
`J'` is an independence set. -/
theorem IsIndependenceSet.mono {G X : Type*} [SMul G X] {A₀ A₁ : Set X} {J' J : Set G}
    (hsub : J' ⊆ J) (hJ : IsIndependenceSet A₀ A₁ J) : IsIndependenceSet A₀ A₁ J' :=
  fun _ hne hIJ' s ↦ hJ hne (hIJ'.trans hsub) s

/-- Right-translation invariance of `IsIndependenceSet` under a group action: if `J` is an
independence set for `(A₀, A₁)`, then `J * {t}` is an independence set for `(A₀, A₁)`. -/
theorem IsIndependenceSet.mul_singleton {G X : Type*} [Group G] [MulAction G X]
    {A₀ A₁ : Set X} {J : Set G} (hJ : IsIndependenceSet A₀ A₁ J) (t : G) :
    IsIndependenceSet A₀ A₁ (J * ({t} : Set G)) := by
  classical
  intro I hIne hIJ s
  let emb : G ↪ G := ⟨fun g ↦ g * t⁻¹, mul_left_injective (t⁻¹)⟩
  let I' : Finset G := I.map emb
  have hI'_sub : (I' : Set G) ⊆ J := fun h hh ↦ by
    rcases Finset.mem_map.mp hh with ⟨g, hgI, rfl⟩
    obtain ⟨j, hjJ, _, ht_eq, hmul⟩ := Set.mem_mul.mp (hIJ hgI)
    rw [mem_singleton_iff.mp ht_eq] at hmul; simpa [emb, ← hmul, mul_assoc] using hjJ
  let s' : I' → Bool := fun h ↦ s ⟨h.val * t, by
    rcases Finset.mem_map.mp h.property with ⟨g, hgI, heq⟩
    exact (by simpa [emb, mul_assoc] using congr_arg (· * t) heq : g = h.val * t) ▸ hgI⟩
  obtain ⟨y, hy⟩ := hJ hIne.map hI'_sub s'
  refine ⟨t⁻¹ • y, fun g ↦ ?_⟩
  let h : I' := ⟨g.val * t⁻¹, Finset.mem_map.mpr ⟨g.val, g.property, rfl⟩⟩
  rw [show (g : G) • (t⁻¹ • y) = (h : G) • y by simp [h, mul_smul],
    show s g = s' h by dsimp only [s', h]; congr 1; ext; simp [mul_assoc]]
  exact hy h

/-- Directed-union closure of `IsIndependenceSet`: if `J : ℕ → Set G` is a monotone chain of
independence sets for `(A₀, A₁)`, then `⋃ n, J n` is an independence set for `(A₀, A₁)`. -/
theorem isIndependenceSet_iUnion_of_monotone {G X : Type*} [SMul G X] {A₀ A₁ : Set X}
    {J : ℕ → Set G} (hmono : Monotone J) (hJ : ∀ n, IsIndependenceSet A₀ A₁ (J n)) :
    IsIndependenceSet A₀ A₁ (⋃ n, J n) := by
  classical
  intro I hIne hI_sub s
  choose idx hidx using fun g : I ↦ mem_iUnion.mp (hI_sub g.property)
  exact hJ (Finset.univ.sup idx) hIne
    (fun g hg ↦ hmono (Finset.le_sup (Finset.mem_univ (⟨g, hg⟩ : I))) (hidx ⟨g, hg⟩)) s

/-- **Compact full-orbit realization lemma**: if `X` is a compact space with continuous scalar
action `[ContinuousConstSMul G X]`, `A₀` and `A₁` are closed subsets of `X`, and `J ⊆ G` is a
nonempty independence set for `(A₀, A₁)` (or `Nonempty X` when `J = ∅`), then every infinite
pattern `s : J → Bool` is followed by at least one point `x : X` (`∀ j : J, (j : G) • x ∈
if s j then A₁ else A₀`). -/
theorem IsIndependenceSet.exists_orbit_realization {G X : Type*} [TopologicalSpace X]
    [CompactSpace X] [SMul G X] [ContinuousConstSMul G X] {A₀ A₁ : Set X}
    (hA₀ : IsClosed A₀) (hA₁ : IsClosed A₁) {J : Set G} (hJ : IsIndependenceSet A₀ A₁ J)
    [Nonempty X] (s : J → Bool) :
    ∃ x : X, ∀ j : J, (j : G) • x ∈ if s j then A₁ else A₀ := by
  classical
  let K : J → Set X := fun j ↦ (fun x : X ↦ (j : G) • x) ⁻¹' (if s j then A₁ else A₀)
  have hK_closed : ∀ j : J, IsClosed (K j) := fun j ↦
    IsClosed.preimage (continuous_const_smul (j : G)) (by cases s j <;> assumption)
  have hfip : ∀ u : Finset J, (Set.univ ∩ ⋂ j ∈ u, K j).Nonempty := fun u ↦ by
    rcases u.eq_empty_or_nonempty with rfl | hune
    · obtain ⟨x₀⟩ := ‹Nonempty X›; exact ⟨x₀, by simp⟩
    · let I : Finset G := u.map ⟨Subtype.val, Subtype.val_injective⟩
      have hIJ : (I : Set G) ⊆ J := fun g hg ↦ by
        rcases Finset.mem_map.mp hg with ⟨j, _, rfl⟩; exact j.property
      obtain ⟨x, hx⟩ := hJ hune.map hIJ (fun g ↦ s ⟨g.val, hIJ g.property⟩)
      refine ⟨x, mem_univ x, mem_iInter₂.mpr fun j hju ↦ ?_⟩
      simpa [K] using hx ⟨j.val, Finset.mem_map.mpr ⟨j, hju, rfl⟩⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.inter_iInter_nonempty K hK_closed hfip
  exact ⟨x, fun j ↦ mem_iInter.mp hx j⟩

/-- Any nonempty finite independence set `I : Finset G` for `A₀, A₁ ⊆ X` forces at least
`2 ^ I.card` elements in any finite subcover of `Set.univ` from
`actionDynSetCover (I : Set G) {A₀ᶜ, A₁ᶜ}`. -/
theorem two_pow_card_le_subcoverMincard_of_isIndependenceSet {G X : Type*} [SMul G X]
    {A₀ A₁ : Set X} {I : Finset G} (hIne : I.Nonempty)
    (hI : IsIndependenceSet A₀ A₁ (I : Set G)) :
    ((2 ^ I.card : ℕ) : ℕ∞) ≤
      subcoverMincard (Set.univ : Set X)
        (actionDynSetCover (I : Set G) ({A₀ᶜ, A₁ᶜ} : Set (Set X))) := by
  classical
  rcases eq_top_or_lt_top (subcoverMincard (Set.univ : Set X)
    (actionDynSetCover (I : Set G) ({A₀ᶜ, A₁ᶜ} : Set (Set X)))) with htop | hfin
  · exact htop ▸ le_top
  obtain ⟨C_sub, hC_sub, hC_cov, hC_card⟩ := (subcoverMincard_finite_iff _ _).mp hfin
  choose x_of hx_of using fun s : I → Bool ↦ hI hIne Subset.rfl s
  choose E_of hE_mem hxE using fun s : I → Bool ↦ mem_iUnion₂.mp (hC_cov (mem_univ (x_of s)))
  have hinj : Function.Injective (fun s : I → Bool ↦ (⟨E_of s, hE_mem s⟩ : C_sub)) :=
    fun s₁ s₂ heq ↦ by
      have hE_eq : E_of s₁ = E_of s₂ := congr_arg Subtype.val heq
      obtain ⟨B, hBU, hE_repr⟩ :=
        (mem_actionDynSetCover_of_nonempty (show (I : Set G).Nonempty from hIne)).mp
          (hC_sub (hE_mem s₁))
      funext g
      have hg1 : (g : G) • x_of s₁ ∈ B g := by
        have h := hxE s₁; rw [hE_repr, mem_iInter] at h; exact h g
      have hg2 : (g : G) • x_of s₂ ∈ B g := by
        have h := hE_eq ▸ hxE s₂; rw [hE_repr, mem_iInter] at h; exact h g
      have hBmem : B g = A₀ᶜ ∨ B g = A₁ᶜ := by simpa using hBU g
      have h1 := hx_of s₁ g; have h2 := hx_of s₂ g
      cases hs1 : s₁ g <;> cases hs2 : s₂ g <;>
        simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at h1 h2
      · rfl
      · rcases hBmem with hB0 | hB1; exacts [(hB0 ▸ hg1) h1 |>.elim, (hB1 ▸ hg2) h2 |>.elim]
      · rcases hBmem with hB0 | hB1; exacts [(hB0 ▸ hg2) h2 |>.elim, (hB1 ▸ hg1) h1 |>.elim]
      · rfl
  have hcard := (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe C_sub)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
  exact (WithTop.coe_le_coe.mpr hcard).trans_eq hC_card

private lemma card_Icc_neg_self (n : ℕ) : (Finset.Icc (-n : ℤ) n).card = 2 * n + 1 := by
  rw [Int.card_Icc]; omega

private lemma count_Icc_neg_self_ne (n : ℕ) :
    ¬ ((Measure.count : Measure ℤ) ((Finset.Icc (-n : ℤ) n : Finset ℤ) : Set ℤ) = 0 ∨
      (Measure.count : Measure ℤ) ((Finset.Icc (-n : ℤ) n : Finset ℤ) : Set ℤ) = ⊤) := by
  rw [Measure.count_apply_finset, card_Icc_neg_self]
  exact not_or.mpr ⟨Nat.cast_ne_zero.mpr (by omega), ENNReal.natCast_ne_top _⟩

private lemma log_two_eq_ereal : ENNReal.log (2 : ℝ≥0∞) = (Real.log 2 : EReal) := by
  simpa using ENNReal.log_of_nnreal (x := (2 : ℝ≥0)) two_ne_zero

/-- Positive witness: under the `ℤ`-shift on `ℤ → Bool`, the disjoint closed cylinders
`{f | f 0 = false}` and `{f | f 0 = true}` have `Set.univ` as an independence set, and the
open-cover entropy along `F n = Finset.Icc (-n : ℤ) n` is at least `Real.log 2 > 0`. -/
theorem isIndependenceSet_and_actionCoverEntropy_pos_shift_bool :
    @IsIndependenceSet ℤ (ℤ → Bool) ⟨fun g f k ↦ f (g + k)⟩
      {f : ℤ → Bool | f 0 = false} {f : ℤ → Bool | f 0 = true} (Set.univ : Set ℤ) ∧
      (Real.log 2 : EReal) ≤
        @actionCoverEntropy ℤ (ℤ → Bool) _ _ ⟨fun g f k ↦ f (g + k)⟩
          (Measure.count : Measure ℤ)
          (fun n : ℕ ↦ ((Finset.Icc (-n : ℤ) n : Finset ℤ) : Set ℤ))
          (Set.univ : Set (ℤ → Bool)) ∧
      (0 : EReal) <
        @actionCoverEntropy ℤ (ℤ → Bool) _ _ ⟨fun g f k ↦ f (g + k)⟩
          (Measure.count : Measure ℤ)
          (fun n : ℕ ↦ ((Finset.Icc (-n : ℤ) n : Finset ℤ) : Set ℤ))
          (Set.univ : Set (ℤ → Bool)) := by
  classical
  let sm : SMul ℤ (ℤ → Bool) := ⟨fun g f k ↦ f (g + k)⟩
  let A₀ : Set (ℤ → Bool) := {f | f 0 = false}
  let A₁ : Set (ℤ → Bool) := {f | f 0 = true}
  have hInd : @IsIndependenceSet ℤ (ℤ → Bool) sm A₀ A₁ (Set.univ : Set ℤ) := fun I _ _ s ↦
    ⟨fun k ↦ if hk : k ∈ I then s ⟨k, hk⟩ else false, fun g ↦ by
      cases hs : s g <;>
        change (if (g : ℤ) + 0 ∈ I then s ⟨(g : ℤ) + 0, by simp⟩ else false) = _ <;> simp [hs]⟩
  let U : Set (Set (ℤ → Bool)) := {A₀ᶜ, A₁ᶜ}
  have hU : IsOpenCover (Set.univ : Set (ℤ → Bool)) U := by
    refine ⟨by rintro E (rfl | rfl) <;>
      exact (isClosed_singleton.preimage (continuous_apply 0)).isOpen_compl, fun f _ ↦ ?_⟩
    rcases Bool.dichotomy (f 0) with hf | hf
    · exact mem_sUnion.mpr ⟨A₁ᶜ, Or.inr rfl, by simp [A₁, hf]⟩
    · exact mem_sUnion.mpr ⟨A₀ᶜ, Or.inl rfl, by simp [A₀, hf]⟩
  let F : ℕ → Set ℤ := fun n ↦ ((Finset.Icc (-n : ℤ) n : Finset ℤ) : Set ℤ)
  have hlog : (Real.log 2 : EReal) ≤
      @actionCoverEntropy ℤ (ℤ → Bool) _ _ sm (Measure.count : Measure ℤ) F Set.univ := by
    refine le_trans ?_
      (le_iSup₂ (f := fun (V : Set (Set (ℤ → Bool))) (_ : IsOpenCover Set.univ V) ↦
        @actionCoverEntropyOf ℤ (ℤ → Bool) _ sm (Measure.count : Measure ℤ) F Set.univ V) U hU)
    rw [actionCoverEntropyOf_def, foelnerExpGrowthSup_def]
    refine le_limsup_of_frequently_le (Eventually.of_forall fun n ↦ ?_).frequently
    have hcard := card_Icc_neg_self n
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (count_Icc_neg_self_ne n),
      Measure.count_apply_finset, hcard, ENNReal.toReal_natCast]
    have hpow := @two_pow_card_le_subcoverMincard_of_isIndependenceSet ℤ (ℤ → Bool) sm A₀ A₁
      (Finset.Icc (-n : ℤ) n) (Finset.card_pos.mp (by omega)) (hInd.mono (subset_univ _))
    have hdiv := monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg (2 * n + 1)))
      (show (((2 * n + 1 : ℕ) : ℝ) : EReal) * (Real.log 2 : EReal) ≤ ENNReal.log (subcoverMincard
          (Set.univ : Set (ℤ → Bool)) (@actionDynSetCover ℤ (ℤ → Bool) sm (F n) U)).toENNReal by
        rw [EReal.coe_natCast, ← log_two_eq_ereal, ← ENNReal.log_pow]
        exact ENNReal.log_monotone (by simpa [F, U, hcard] using ENat.toENNReal_mono hpow))
    dsimp only at hdiv
    rwa [← EReal.coe_mul, ← EReal.coe_div, mul_div_cancel_left₀ _ (by positivity)] at hdiv
  exact ⟨hInd, hlog, (EReal.coe_pos.mpr (Real.log_pos one_lt_two)).trans_le hlog⟩

/-- Negative witness: for the trivial `ℤ`-action on `Fin 2` along `F n = Finset.Icc (-n : ℤ) n`,
open-cover entropy vanishes and `{0, 1}` is not an independence set for `({0}, {1})`. -/
theorem actionCoverEntropy_trivial_fin_two_and_not_isIndependenceSet :
    @actionCoverEntropy ℤ (Fin 2) _ _ ⟨fun _ x ↦ x⟩ (Measure.count : Measure ℤ)
      (fun n : ℕ ↦ ((Finset.Icc (-n : ℤ) n : Finset ℤ) : Set ℤ))
      (Set.univ : Set (Fin 2)) = 0 ∧
    ¬ @IsIndependenceSet ℤ (Fin 2) ⟨fun _ x ↦ x⟩
      ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) ({0, 1} : Set ℤ) := by
  classical
  let sm : SMul ℤ (Fin 2) := ⟨fun _ x ↦ x⟩
  let F : ℕ → Set ℤ := fun n ↦ ((Finset.Icc (-n : ℤ) n : Finset ℤ) : Set ℤ)
  refine ⟨le_antisymm ?_ ?_, fun hInd ↦ ?_⟩
  · refine iSup₂_le fun U hU ↦ ?_
    choose A hAU hxA using fun x : Fin 2 ↦ mem_sUnion.mp (hU.2 (mem_univ x))
    have hU_le : ∀ n : ℕ, subcoverMincard (Set.univ : Set (Fin 2))
        (@actionDynSetCover ℤ (Fin 2) sm (F n) U) ≤ (2 : ℕ∞) := fun n ↦
      ((IsCoverRefinement.of_subset fun B hBU ↦ (@mem_actionDynSetCover_of_nonempty ℤ (Fin 2) sm
        (F n) ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ U B).mpr ⟨fun _ ↦ B, fun _ ↦ hBU, by
          ext x; exact ⟨fun hx ↦ mem_iInter.mpr fun _ ↦ hx,
            fun hx ↦ mem_iInter.mp hx ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩⟩
        ).subcoverMincard_le Set.univ).trans ((subcoverMincard_le_card (G := Finset.univ.image A)
          (fun _ hE ↦ by rcases Finset.mem_image.mp (Finset.mem_coe.mp hE) with ⟨x, _, rfl⟩
                         exact hAU x) (fun x _ ↦ mem_iUnion₂.mpr
            ⟨A x, Finset.mem_image_of_mem A (Finset.mem_univ x), hxA x⟩)).trans
          (WithTop.coe_le_coe.mpr (Finset.card_image_le.trans (by simp))))
    have htend : Tendsto (fun n : ℕ ↦ ((Real.log 2 / (2 * (n : ℝ) + 1) : ℝ) : EReal))
        atTop (𝓝 (0 : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp <| by
        simpa using (tendsto_const_nhds (x := Real.log 2)).div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
    rw [actionCoverEntropyOf_def, foelnerExpGrowthSup_def]
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans htend.limsup_eq.le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (count_Icc_neg_self_ne n),
      Measure.count_apply_finset, card_Icc_neg_self, ENNReal.toReal_natCast]
    change ENNReal.log (subcoverMincard (Set.univ : Set (Fin 2))
        (@actionDynSetCover ℤ (Fin 2) sm (F n) U)).toENNReal / (((2 * n + 1 : ℕ) : ℝ) : EReal) ≤
      ((Real.log 2 / (2 * (n : ℝ) + 1) : ℝ) : EReal)
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, EReal.coe_div] using
      monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg (2 * n + 1))) <| by
        simpa [log_two_eq_ereal] using ENNReal.log_monotone (ENat.toENNReal_mono (hU_le n))
  · have hU₀ : IsOpenCover (Set.univ : Set (Fin 2)) {Set.univ} :=
      ⟨fun _ hE ↦ (mem_singleton_iff.mp hE) ▸ isOpen_univ,
       fun _ _ ↦ mem_sUnion.mpr ⟨_, rfl, trivial⟩⟩
    refine le_trans ?_ (le_iSup₂ (f := fun (V : Set (Set (Fin 2))) (_ : IsOpenCover Set.univ V) ↦
      @actionCoverEntropyOf ℤ (Fin 2) _ sm (Measure.count : Measure ℤ) F Set.univ V) {Set.univ} hU₀)
    rw [actionCoverEntropyOf_def, foelnerExpGrowthSup_def]
    refine le_limsup_of_frequently_le (Eventually.of_forall fun n ↦ ?_).frequently
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (count_Icc_neg_self_ne n)]
    exact EReal.div_nonneg (ENNReal.zero_le_log_iff.mpr
      (by simpa using ENat.toENNReal_mono (one_le_subcoverMincard_iff.mpr Set.univ_nonempty)))
      (EReal.coe_nonneg.mpr ENNReal.toReal_nonneg)
  · obtain ⟨x, hx⟩ := hInd (I := ({0, 1} : Finset ℤ)) ⟨0, by simp⟩ (by simp)
      (fun g ↦ decide (g.val = 1))
    have h0 := hx ⟨0, by simp⟩; have h1 := hx ⟨1, by simp⟩
    change x ∈ if decide ((0 : ℤ) = 1) then ({1} : Set (Fin 2)) else ({0} : Set (Fin 2)) at h0
    change x ∈ if decide ((1 : ℤ) = 1) then ({1} : Set (Fin 2)) else ({0} : Set (Fin 2)) at h1
    exact absurd ((by simpa using h0 : x = 0).symm.trans (by simpa using h1 : x = 1)) (by decide)

/-- Finite-group sharpness witness: for the trivial `Unit`-action on `Set.Icc (0 : ℝ) 1` along
`F n = Set.univ`, open-cover entropy equals `⊤ > 0`. -/
theorem actionCoverEntropy_trivial_unit_Icc_eq_top :
    @actionCoverEntropy Unit (Set.Icc (0 : ℝ) 1) _ _ ⟨fun _ x ↦ x⟩
      (Measure.count : Measure Unit) (fun _ : ℕ ↦ (Set.univ : Set Unit))
      (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = ⊤ := by
  classical
  let sm : SMul Unit (Set.Icc (0 : ℝ) 1) := ⟨fun _ x ↦ x⟩
  let F : ℕ → Set Unit := fun _ ↦ Set.univ
  let ent := @actionCoverEntropy Unit (Set.Icc (0 : ℝ) 1) _ _ sm (Measure.count : Measure Unit) F
    (Set.univ : Set (Set.Icc (0 : ℝ) 1))
  suffices hforall : ∀ M : ℝ, (M : EReal) ≤ ent by
    by_contra hne; rcases eq_or_ne ent ⊥ with hbot | hnbot
    · exact absurd (hbot ▸ hforall 0) (by decide)
    · lift ent to ℝ using ⟨hne, hnbot⟩ with r hr
      linarith [EReal.coe_le_coe_iff.mp (hforall (r + 1))]
  intro M; obtain ⟨k, hk_ge⟩ := exists_nat_gt (Real.exp M)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hk_ge; linarith [Real.exp_pos M]
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let r : ℝ := 1 / (2 * (k : ℝ))
  let U : Set (Set (Set.Icc (0 : ℝ) 1)) := Set.range fun x : Set.Icc (0 : ℝ) 1 ↦ Metric.ball x r
  have hU : IsOpenCover (Set.univ : Set (Set.Icc (0 : ℝ) 1)) U :=
    ⟨by rintro _ ⟨x, rfl⟩; exact Metric.isOpen_ball,
     fun x _ ↦ mem_sUnion.mpr ⟨Metric.ball x r, ⟨x, rfl⟩, Metric.mem_ball_self (by positivity)⟩⟩
  refine le_trans (EReal.coe_le_coe_iff.mpr
      ((Real.log_exp M) ▸ Real.log_le_log (Real.exp_pos M) hk_ge.le)) (le_trans ?_
    (le_iSup₂ (f := fun (V : Set (Set (Set.Icc (0 : ℝ) 1)))
        (_ : IsOpenCover (Set.univ : Set (Set.Icc (0 : ℝ) 1)) V) ↦
      @actionCoverEntropyOf Unit (Set.Icc (0 : ℝ) 1) _ sm (Measure.count : Measure Unit) F
        Set.univ V) U hU))
  have hdyn_eq : ∀ n : ℕ, @actionDynSetCover Unit (Set.Icc (0 : ℝ) 1) sm (F n) U = U := fun n ↦ by
    ext E
    rw [@mem_actionDynSetCover_of_nonempty Unit (Set.Icc (0 : ℝ) 1) sm (F n) Set.univ_nonempty]
    refine ⟨fun ⟨A, hAU, hE⟩ ↦ ?_, fun hEU ↦ ⟨fun _ ↦ E, fun _ ↦ hEU, by
      ext x; exact ⟨fun hx ↦ mem_iInter.mpr fun _ ↦ hx,
        fun hx ↦ mem_iInter.mp hx ⟨(), mem_univ ()⟩⟩⟩⟩
    exact (show E = A ⟨(), mem_univ ()⟩ by
      rw [hE]; ext x; exact ⟨fun hx ↦ mem_iInter.mp hx ⟨(), mem_univ ()⟩,
        fun hx ↦ mem_iInter.mpr fun g ↦ (Subsingleton.elim g ⟨(), mem_univ ()⟩) ▸ hx⟩) ▸ hAU _
  have hcard_ge : (k : ℕ∞) ≤ subcoverMincard (Set.univ : Set (Set.Icc (0 : ℝ) 1)) U := by
    refine le_iInf₂ fun C_sub hC_sub ↦ le_iInf fun hC_cov ↦ WithTop.coe_le_coe.mpr ?_
    let p : Fin k → Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨(i : ℝ) / k, div_nonneg (Nat.cast_nonneg _) hk_real_pos.le,
        div_le_one_of_le₀ (by exact_mod_cast i.isLt.le) hk_real_pos.le⟩
    choose B hBC hpB using fun i : Fin k ↦ mem_iUnion₂.mp (hC_cov (mem_univ (p i)))
    refine (Fintype.card_le_of_injective (fun i : Fin k ↦ (⟨B i, hBC i⟩ : C_sub))
      fun i j hij ↦ ?_).trans_eq (Fintype.card_coe C_sub) |>.trans_eq' (Fintype.card_fin k)
    by_contra hne; have hBij : B i = B j := congr_arg Subtype.val hij
    obtain ⟨x, hx_eq⟩ := mem_range.mp (hC_sub (hBC i))
    have hdist_lt : dist (p i) (p j) < 1 / (k : ℝ) :=
      (dist_triangle_right _ _ _).trans_lt <| (add_lt_add (Metric.mem_ball.mp (hx_eq ▸ hpB i))
        (Metric.mem_ball.mp (hx_eq ▸ hBij ▸ hpB j))).trans_eq (by simp only [r]; ring)
    have hne_z : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hne)
    have hdist_ge : 1 / (k : ℝ) ≤ dist (p i) (p j) := by
      change 1 / (k : ℝ) ≤ |(i : ℝ) / k - (j : ℝ) / k|
      rw [← sub_div, abs_div, abs_of_pos hk_real_pos]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hne_z) hk_real_pos.le
    linarith
  rw [actionCoverEntropyOf_def, foelnerExpGrowthSup_def]
  refine le_limsup_of_frequently_le (Eventually.of_forall fun n ↦ ?_).frequently
  rw [hdyn_eq n, show (Measure.count : Measure Unit) (F n) = 1 by simp [F, Measure.count_univ]]
  simp only [one_ne_zero, one_ne_top, or_self, ↓reduceIte, ENNReal.toReal_one,
    EReal.coe_one, div_one]
  simpa [show ENNReal.log (k : ℝ≥0∞) = (Real.log k : EReal) by
    simpa using ENNReal.log_of_nnreal (x := (k : ℝ≥0)) (Nat.cast_ne_zero.mpr hk_pos.ne')] using
    ENNReal.log_monotone (ENat.toENNReal_mono hcard_ge)

end IndependenceAndKerrLi

end Dynamics
