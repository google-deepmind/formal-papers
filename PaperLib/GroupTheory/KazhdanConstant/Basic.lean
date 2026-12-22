module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.PropertyT.KazhdanPair

import PaperLib.GroupTheory.PropertyTau.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Quantitative Kazhdan Constants of Groups

This module develops quantitative almost-invariant vectors and Kazhdan constants
`Group.kazhdanConstant G S` for discrete groups `G` and subsets `S ⊆ G` within the unitary
representation framework of `TauCeti.GroupTheory.PropertyT`. For finite groups, cyclic reduction
removes universe and completeness assumptions (`Group.kazhdanConstant_mul_norm_le_of_finite`),
yielding quantitative projection onto invariants, subgroup restriction, normal-quotient, and
external semidirect-product bounds, plus sharpness witnesses on `Equiv.Perm (Fin n)`.

## Main declarations

* `ContRepresentation.IsAlmostInvariant`: quantitative `(S, ε)`-almost-invariance predicate.
* `Group.kazhdanConstant`: quantitative Kazhdan constant `κ(G, S)`.
* `Group.kazhdanConstant_ge_of_isKazhdanPair`, `Group.isKazhdanPair_of_le_kazhdanConstant`:
  two-way bridge with `Subgroup.IsKazhdanPair`.
* `Group.kazhdanConstant_mul_norm_le_of_finite`,
  `Group.exists_mem_kazhdanConstant_mul_norm_le_of_finite`: finite-group cyclic reduction bounds.
* `MulEquiv.kazhdanConstant_image`, `MulEquiv.kazhdanConstant_image_of_finite`: isomorphism
  invariance of Kazhdan constants.
* `Group.sqrt_two_le_kazhdanConstant_univ`, `Group.div_kazhdanConstant_pow_le`,
  `Subgroup.closure_eq_top_of_kazhdanConstant_pos`: `√2` bound, word-power bound, and generation.
* `ContRepresentation.IsAlmostInvariant.exists_invariant_norm_sub_lt`,
  `ContRepresentation.IsAlmostInvariant.univ_of_kazhdanConstant_pos`: projection to invariants and
  uniform `G`-almost-invariance upgrade.
* `Group.kazhdanConstant_subgroup_inter_union_le`, `Group.kazhdanConstant_quotient_le`,
  `SemidirectProduct.kazhdanConstant_union_ge`: subgroup, quotient, and semidirect-product bounds.
* `Group.kazhdanConstant_perm_fin_two`, `Group.kazhdanConstant_perm_eq_zero_of_lt_two`,
  `Group.kazhdanConstant_perm_swap_finRotate_le`: base-case and sharpness witnesses on `Perm`.

## References

* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal InnerProductSpace Pointwise

universe u v

/-! ### Almost-invariant vectors -/

namespace ContRepresentation

/-- A vector `ξ : V` in a continuous complex inner-product representation `π` of `G` is
`(S, ε)`-*almost invariant* if `‖π s ξ - ξ‖ < ε * ‖ξ‖` for every `s ∈ S`. -/
def IsAlmostInvariant {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : ContRepresentation ℂ G V) (S : Set G) (ε : ℝ) (ξ : V) : Prop :=
  ∀ s ∈ S, ‖π s ξ - ξ‖ < ε * ‖ξ‖

/-- Definitional unfolding of `ContRepresentation.IsAlmostInvariant`. -/
theorem isAlmostInvariant_def {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : ContRepresentation ℂ G V) (S : Set G) (ε : ℝ) (ξ : V) :
    π.IsAlmostInvariant S ε ξ ↔ ∀ s ∈ S, ‖π s ξ - ξ‖ < ε * ‖ξ‖ := Iff.rfl

@[simp, grind =]
theorem isAlmostInvariant_iff {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} {S : Set G} {ε : ℝ} {ξ : V} :
    π.IsAlmostInvariant S ε ξ ↔ ∀ s ∈ S, ‖π s ξ - ξ‖ < ε * ‖ξ‖ := Iff.rfl

/-- Almost-invariance is antitonic in the subset `S ⊆ T`. -/
theorem IsAlmostInvariant.mono_set {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} {S T : Set G} {ε : ℝ} {ξ : V}
    (h : π.IsAlmostInvariant T ε ξ) (hST : S ⊆ T) : π.IsAlmostInvariant S ε ξ :=
  fun s hs ↦ h s (hST hs)

/-- Almost-invariance is monotonic in the threshold `ε₁ ≤ ε₂`. -/
theorem IsAlmostInvariant.mono_eps {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} {S : Set G} {ε₁ ε₂ : ℝ} {ξ : V}
    (h : π.IsAlmostInvariant S ε₁ ξ) (hε : ε₁ ≤ ε₂) : π.IsAlmostInvariant S ε₂ ξ :=
  fun s hs ↦ (h s hs).trans_le (mul_le_mul_of_nonneg_right hε (norm_nonneg ξ))

private theorem mem_invariantsOrthogonal_ofPerm {G α : Type*} [Group G] [Fintype α] [Nonempty α]
    {φ : G →* Equiv.Perm α} (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    {v : EuclideanSpace ℂ α} (hsum : ∑ i : α, v i = 0) :
    v ∈ (ContRepresentation.ofPerm φ).invariantsᗮ := by
  rw [Submodule.mem_orthogonal]; intro w hw
  obtain ⟨i₀⟩ := ‹Nonempty α›
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  calc
    ∑ i : α, v i * star (w i) = ∑ i : α, v i * star (w i₀) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [ofPerm_invariant_eq_const htrans hw i i₀]
    _ = (∑ i : α, v i) * star (w i₀) := (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [hsum, zero_mul]

private theorem sum_orbit_mem_invariants {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : ContRepresentation ℂ G V) (ξ : V) :
    (∑ g : G, π g ξ) ∈ π.invariants := fun h ↦ by
  rw [map_sum]
  simp_rw [show ∀ g : G, π h (π g ξ) = π (h * g) ξ from fun g ↦ by
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]]
  exact Equiv.sum_comp (Equiv.mulLeft h) fun g ↦ π g ξ

end ContRepresentation

/-! ### Quantitative Kazhdan constant and basic properties -/

namespace Group

/-- Quantitative Kazhdan constant `κ(G, S)` of a group `G : Type u` with respect to `S : Set G`,
defined as the infimum of `sSup (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S))` over all unitary
representations `π` of `G` on complex Hilbert spaces `H : Type u` with `π.invariants = ⊥` and unit
vectors `ξ : H`. -/
noncomputable def kazhdanConstant (G : Type u) [Group G] (S : Set G) : ℝ :=
  sInf {r : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (π : ContRepresentation ℂ G H),
    π.IsUnitary ∧ π.invariants = ⊥ ∧
    ∃ ξ : H, ‖ξ‖ = 1 ∧ r = sSup (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S))}

/-- Definitional unfolding of `Group.kazhdanConstant`. -/
theorem kazhdanConstant_def (G : Type u) [Group G] (S : Set G) :
    kazhdanConstant G S =
      sInf {r : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H)
        (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : ContRepresentation ℂ G H),
        π.IsUnitary ∧ π.invariants = ⊥ ∧
        ∃ ξ : H, ‖ξ‖ = 1 ∧ r = sSup (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S))} := (rfl)

private noncomputable def dispSup {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : ContRepresentation ℂ G V) (S : Set G) (ξ : V) : ℝ :=
  sSup (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S))

private def kazhdanSet (G : Type u) [Group G] (S : Set G) : Set ℝ :=
  {r : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (π : ContRepresentation ℂ G H),
    π.IsUnitary ∧ π.invariants = ⊥ ∧
    ∃ ξ : H, ‖ξ‖ = 1 ∧ r = sSup (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S))}

private theorem kazhdanConstant_eq_sInf_kazhdanSet (G : Type u) [Group G] (S : Set G) :
    kazhdanConstant G S = sInf (kazhdanSet G S) := (rfl)

private theorem dispSup_bddAbove {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) (S : Set G)
    (ξ : V) : BddAbove (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S)) := by
  refine ⟨2 * ‖ξ‖, ?_⟩; rintro x (rfl | ⟨s, _, rfl⟩)
  · positivity
  · exact (norm_sub_le _ _).trans_eq (by rw [hπ.norm_map, two_mul])

private theorem dispSup_nonneg {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) (S : Set G)
    (ξ : V) : 0 ≤ dispSup π S ξ := le_csSup (dispSup_bddAbove hπ S ξ) (Set.mem_insert 0 _)

private theorem norm_sub_le_dispSup {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) {S : Set G}
    {s : G} (hs : s ∈ S) (ξ : V) : ‖π s ξ - ξ‖ ≤ dispSup π S ξ :=
  le_csSup (dispSup_bddAbove hπ S ξ) (Set.mem_insert_of_mem 0 ⟨s, hs, rfl⟩)

private theorem dispSup_le_iff {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) (S : Set G)
    (ξ : V) {B : ℝ} : dispSup π S ξ ≤ B ↔ 0 ≤ B ∧ ∀ s ∈ S, ‖π s ξ - ξ‖ ≤ B := by
  rw [dispSup, csSup_le_iff (dispSup_bddAbove hπ S ξ) (Set.insert_nonempty _ _),
    Set.forall_mem_insert, Set.forall_mem_image]

private theorem dispSup_le_two_mul_norm {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) (S : Set G)
    (ξ : V) : dispSup π S ξ ≤ 2 * ‖ξ‖ :=
  (dispSup_le_iff hπ S ξ).mpr ⟨by positivity,
    fun _ _ ↦ (norm_sub_le _ _).trans_eq (by rw [hπ.norm_map, two_mul])⟩

private theorem kazhdanSet_bddBelow (G : Type u) [Group G] (S : Set G) :
    BddBelow (kazhdanSet G S) :=
  ⟨0, fun _ ⟨_, _, _, _, _, hπ, _, ξ, _, hr⟩ ↦ hr ▸ dispSup_nonneg hπ S ξ⟩

private noncomputable def leftRegularLI (G : Type u) [Group G] (g : G) :
    lp (fun _ : G ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : G ↦ ℂ) 2 where
  toFun f := ⟨fun x ↦ f (g⁻¹ * x),
    memℓp_gen (((Equiv.mulLeft g⁻¹).hasSum_iff.mpr (lp.hasSum_norm (by norm_num) f)).summable)⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' f := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    let y : lp (fun _ : G ↦ ℂ) 2 := ⟨fun x ↦ f (g⁻¹ * x),
      memℓp_gen (((Equiv.mulLeft g⁻¹).hasSum_iff.mpr (lp.hasSum_norm hp f)).summable)⟩
    exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _)
      ((lp.hasSum_norm hp y).unique ((Equiv.mulLeft g⁻¹).hasSum_iff.mpr (lp.hasSum_norm hp f)))

private noncomputable def leftRegularLp (G : Type u) [Group G] :
    ContRepresentation ℂ G (lp (fun _ : G ↦ ℂ) 2) :=
  .ofMonoidHom
    { toFun g := (leftRegularLI G g).toContinuousLinearMap
      map_one' := by ext f x; change f ((1 : G)⁻¹ * x) = f x; simp
      map_mul' _ _ := by ext; simp [ContinuousLinearMap.mul_def, leftRegularLI, mul_assoc] }

private theorem isUnitary_leftRegularLp (G : Type u) [Group G] : (leftRegularLp G).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g f ↦ (leftRegularLI G g).norm_map f

private theorem kazhdanSet_nonempty (G : Type u) [Group G] [Nontrivial G] (S : Set G) :
    (kazhdanSet G S).Nonempty := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let ρ := leftRegularLp G; have hρ : ρ.IsUnitary := isUnitary_leftRegularLp G
  let v : lp (fun _ : G ↦ ℂ) 2 := lp.single 2 1 1 - lp.single 2 g₀ 1
  have hv_orth : v ∈ ρ.invariantsᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    have hwg := congrArg (fun u : lp (fun _ : G ↦ ℂ) 2 ↦ u g₀) (hw g₀)
    change w (g₀⁻¹ * g₀) = w g₀ at hwg; rw [inv_mul_cancel] at hwg
    rw [inner_sub_right, lp.inner_single_right, lp.inner_single_right, hwg, sub_self]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 := congrArg (fun u : lp (fun _ : G ↦ ℂ) 2 ↦ u 1) hv0
    simp [v, lp.single_apply, Ne.symm hg₀] at h1
  let H : Type u := ρ.invariantsᗮ
  have : CompleteSpace H := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let v' : H := ⟨v, hv_orth⟩
  exact ⟨_, H, inferInstance, inferInstance, inferInstance, hρ.invariantsOrthogonal,
    hρ.isUnitary_invariantsOrthogonal, hρ.invariants_invariantsOrthogonal, (‖v'‖⁻¹ : ℂ) • v',
    norm_smul_inv_norm (fun h ↦ hv_ne (congrArg Subtype.val h)), rfl⟩

/-- The Kazhdan constant is always nonnegative. -/
theorem kazhdanConstant_nonneg (G : Type u) [Group G] (S : Set G) : 0 ≤ kazhdanConstant G S :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, hπ, _, ξ, _, hr⟩ ↦ hr ▸ dispSup_nonneg hπ S ξ

/-- For a subsingleton group `G`, `Group.kazhdanConstant G S = 0`. -/
theorem kazhdanConstant_of_subsingleton (G : Type u) [Group G] [Subsingleton G] (S : Set G) :
    kazhdanConstant G S = 0 := by
  have hempty : kazhdanSet G S = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, _, π, _, hinv, ξ, hξ1, _⟩ ↦ by
      have hmem : ξ ∈ π.invariants := fun g ↦ by rw [Subsingleton.elim g 1, map_one]; rfl
      rw [hinv, Submodule.mem_bot] at hmem; simp [hmem] at hξ1
  rw [kazhdanConstant_eq_sInf_kazhdanSet, hempty, Real.sInf_empty]

/-- The Kazhdan constant is bounded above by `2`. -/
theorem kazhdanConstant_le_two (G : Type u) [Group G] (S : Set G) : kazhdanConstant G S ≤ 2 := by
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · rw [kazhdanConstant_of_subsingleton]; norm_num
  · obtain ⟨_, H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, rfl⟩ := kazhdanSet_nonempty G S
    exact (csInf_le (kazhdanSet_bddBelow G S) ⟨H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, rfl⟩).trans
      ((dispSup_le_two_mul_norm hπ S ξ).trans_eq (by rw [hξ1, mul_one]))

@[simp]
theorem kazhdanConstant_empty (G : Type u) [Group G] : kazhdanConstant G ∅ = 0 := by
  refine le_antisymm ?_ (kazhdanConstant_nonneg G ∅)
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · rw [kazhdanConstant_of_subsingleton]
  · obtain ⟨_, H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, rfl⟩ := kazhdanSet_nonempty G ∅
    exact (csInf_le (kazhdanSet_bddBelow G ∅)
      ⟨H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, rfl⟩).trans_eq (by simp)

/-- Monotonicity of `Group.kazhdanConstant` in the subset `S ⊆ T`. -/
theorem kazhdanConstant_mono {G : Type u} [Group G] {S T : Set G} (hST : S ⊆ T) :
    kazhdanConstant G S ≤ kazhdanConstant G T := by
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · simp [kazhdanConstant_of_subsingleton]
  · refine le_csInf (kazhdanSet_nonempty G T) fun _ ⟨H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, hr⟩ ↦ ?_
    exact hr ▸ (csInf_le (kazhdanSet_bddBelow G S) ⟨H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, rfl⟩).trans
      (csSup_le_csSup (dispSup_bddAbove hπ T ξ) (Set.insert_nonempty _ _)
        (Set.insert_subset_insert (Set.image_mono hST)))

private theorem image_norm_sub_inv {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) (S : Set G)
    (ξ : V) : ((fun s ↦ ‖π s ξ - ξ‖) '' S⁻¹) = ((fun s ↦ ‖π s ξ - ξ‖) '' S) := by
  have hnorm (g : G) : ‖π g⁻¹ ξ - ξ‖ = ‖π g ξ - ξ‖ := by
    rw [← hπ.norm_map g, map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, norm_sub_rev]
  ext x; simp only [Set.mem_image, Set.mem_inv]
  exact ⟨fun ⟨s, hs, hx⟩ ↦ ⟨s⁻¹, hs, by rwa [hnorm]⟩,
    fun ⟨s, hs, hx⟩ ↦ ⟨s⁻¹, by simpa using hs, by rwa [hnorm]⟩⟩

private theorem kazhdanConstant_congr_disp {G : Type u} [Group G] {S T : Set G}
    (h : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {π : ContRepresentation ℂ G H}, π.IsUnitary → ∀ ξ : H,
      insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S) = insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' T)) :
    kazhdanConstant G S = kazhdanConstant G T := by
  have hset : kazhdanSet G S = kazhdanSet G T := by
    ext r; refine ⟨?_, ?_⟩ <;> rintro ⟨H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, rfl⟩
    · exact ⟨H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, congrArg sSup (h hπ ξ)⟩
    · exact ⟨H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, congrArg sSup (h hπ ξ).symm⟩
  rw [kazhdanConstant_eq_sInf_kazhdanSet, kazhdanConstant_eq_sInf_kazhdanSet, hset]

@[simp]
theorem kazhdanConstant_inv {G : Type u} [Group G] (S : Set G) :
    kazhdanConstant G S⁻¹ = kazhdanConstant G S :=
  kazhdanConstant_congr_disp fun hπ ξ ↦ congrArg (insert 0) (image_norm_sub_inv hπ S ξ)

@[simp]
theorem kazhdanConstant_union_inv {G : Type u} [Group G] (S : Set G) :
    kazhdanConstant G (S ∪ S⁻¹) = kazhdanConstant G S :=
  kazhdanConstant_congr_disp fun hπ ξ ↦ by
    rw [Set.image_union, image_norm_sub_inv hπ S ξ, Set.union_self]

@[simp]
theorem kazhdanConstant_insert_one {G : Type u} [Group G] (S : Set G) :
    kazhdanConstant G (insert 1 S) = kazhdanConstant G S :=
  kazhdanConstant_congr_disp fun _ _ ↦ by simp [Set.image_insert_eq]

/-- If `(S, δ)` is a Kazhdan pair for `⊤ ≤ G` and `G` is nontrivial, then
`δ ≤ Group.kazhdanConstant G S`. -/
theorem kazhdanConstant_ge_of_isKazhdanPair {G : Type u} [Group G] [Nontrivial G]
    {S : Finset G} {δ : ℝ} (hK : (⊤ : Subgroup G).IsKazhdanPair.{u} S δ) :
    δ ≤ kazhdanConstant G (S : Set G) := by
  refine le_csInf (kazhdanSet_nonempty G (S : Set G)) ?_
  rintro _ ⟨H, _, _, _, π, hπ, hinv, ξ, hξ1, rfl⟩; by_contra! hlt
  obtain ⟨v, hv0, hv⟩ := (Subgroup.isKazhdanPair_def _ _ _).mp hK H π hπ
    ⟨ξ, hξ1, fun g hg ↦ (norm_sub_le_dispSup hπ (Finset.mem_coe.mpr hg) ξ).trans_lt hlt⟩
  rw [ContRepresentation.invariants_restrict_top, hinv, Submodule.mem_bot] at hv; exact hv0 hv

/-- Any positive real number `0 < δ ≤ Group.kazhdanConstant G S` makes `(S, δ)` a Kazhdan pair for
`⊤ ≤ G`. -/
theorem isKazhdanPair_of_le_kazhdanConstant {G : Type u} [Group G]
    {S : Finset G} {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ kazhdanConstant G (S : Set G)) :
    (⊤ : Subgroup G).IsKazhdanPair.{u} S δ := by
  rw [Subgroup.isKazhdanPair_def]; rintro H _ _ _ ρ hρ ⟨ξ, hξ1, hF⟩
  rw [ContRepresentation.invariants_restrict_top]
  by_cases hbot : ρ.invariants = ⊥
  · exfalso
    have hdisp_lt : dispSup ρ (S : Set G) ξ < δ := by
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simpa [dispSup] using hδ
      · let m : ℝ := S.sup' hne fun g ↦ ‖ρ g ξ - ξ‖
        refine ((dispSup_le_iff hρ _ _).mpr ⟨le_max_left 0 m, fun s hs ↦
          (Finset.le_sup' (fun g ↦ ‖ρ g ξ - ξ‖) (Finset.mem_coe.mp hs)).trans
            (le_max_right 0 m)⟩).trans_lt (max_lt hδ ((Finset.sup'_lt_iff hne).mpr hF))
    have hmem : dispSup ρ (S : Set G) ξ ∈ kazhdanSet G (S : Set G) :=
      ⟨H, inferInstance, inferInstance, inferInstance, ρ, hρ, hbot, ξ, hξ1, rfl⟩
    exact (hle.trans (csInf_le (kazhdanSet_bddBelow G (S : Set G)) hmem)).not_gt hdisp_lt
  · obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact ⟨v, hv0, hv_mem⟩

/-- Group isomorphisms in the same universe preserve `Group.kazhdanConstant`. -/
theorem _root_.MulEquiv.kazhdanConstant_image {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (S : Set G₁) :
    Group.kazhdanConstant G₂ (e '' S) = Group.kazhdanConstant G₁ S := by
  suffices hsub : ∀ {K₁ K₂ : Type u} [Group K₁] [Group K₂] (f : K₁ ≃* K₂) (T : Set K₁),
      Group.kazhdanSet K₂ (f '' T) ⊆ Group.kazhdanSet K₁ T by
    have himg : e.symm '' (e '' S) = S := (Set.image_image _ _ _).trans (by simp)
    have hsymm := hsub e.symm (e '' S); rw [himg] at hsymm
    rw [Group.kazhdanConstant_eq_sInf_kazhdanSet, Group.kazhdanConstant_eq_sInf_kazhdanSet,
      Set.Subset.antisymm (hsub e S) hsymm]
  intro K₁ K₂ _ _ f T; rintro r ⟨H, i1, i2, i3, π₂, hπ₂, hinv₂, ξ, hξ1, rfl⟩
  let π₁ : ContRepresentation ℂ K₁ H := π₂.restrict f.toMonoidHom
  have hinv₁ : π₁.invariants = ⊥ := eq_bot_iff.mpr fun v hv ↦ by
    have hv₂ : v ∈ π₂.invariants := fun g₂ ↦ by
      simpa [π₁, ContRepresentation.restrict_apply_apply] using hv (f.symm g₂)
    rwa [hinv₂] at hv₂
  exact ⟨H, i1, i2, i3, π₁, hπ₂.restrict f.toMonoidHom, hinv₁, ξ, hξ1,
    by rw [Set.image_image]; rfl⟩

/-! ### Finite-group cyclic reduction and basic bounds -/

/-- **Universe-independent Kazhdan bound for finite groups.** For any finite group `G : Type u` and
any unitary representation `π` of `G` with `π.invariants = ⊥` on an arbitrary complex inner product
space `V : Type v` (without completeness assumptions), every vector `ξ : V` satisfies
`kazhdanConstant G S * ‖ξ‖ ≤ sSup (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S))`. -/
theorem kazhdanConstant_mul_norm_le_of_finite {G : Type u} [Group G] [Finite G] (S : Set G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : π.IsUnitary) (hinv : π.invariants = ⊥) (ξ : V) :
    kazhdanConstant G S * ‖ξ‖ ≤ sSup (insert 0 ((fun s ↦ ‖π s ξ - ξ‖) '' S)) := by
  by_cases hξ0 : ξ = 0
  · subst hξ0; rw [norm_zero, mul_zero]; exact dispSup_nonneg hπ S 0
  · let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)
    have hW : ∀ g : G, ∀ u ∈ W, π g u ∈ W := fun g u hu ↦
      Submodule.span_induction (p := fun u _ ↦ π g u ∈ W)
        (fun u hu ↦ by
          obtain ⟨h, rfl⟩ := hu; refine Submodule.subset_span ⟨g * h, ?_⟩
          dsimp only; rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply])
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
        (fun c _ _ hx ↦ by rw [map_smul]; exact W.smul_mem c hx) hu
    have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    let σ : ContRepresentation ℂ G W := π.subrepresentation W hW
    let e : W ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin (Module.finrank ℂ W))) :=
      ((stdOrthonormalBasis ℂ W).reindex Equiv.ulift.symm).repr
    let H : Type u := EuclideanSpace ℂ (ULift.{u} (Fin (Module.finrank ℂ W)))
    let τ : ContRepresentation ℂ G H := ContinuousLinearEquiv.congr e.toContinuousLinearEquiv σ
    have hτ_unit : τ.IsUnitary := (hπ.subrepresentation hW).congr e
    have hτ_inv : τ.invariants = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
      have hyV : (e.symm y : V) ∈ π.invariants := fun g ↦ by
        have hgy := congrArg e.symm (hy g); rw [ContinuousLinearEquiv.congr_apply] at hgy
        change e.symm (e (σ g (e.symm y))) = e.symm y at hgy; rw [e.symm_apply_apply] at hgy
        simpa [σ, ContRepresentation.coe_subrepresentation_apply] using congrArg Subtype.val hgy
      rw [hinv, Submodule.mem_bot] at hyV
      have hyW : e.symm y = 0 := Subtype.ext hyV; simpa using congrArg e hyW
    let ξW : W := ⟨ξ, Submodule.subset_span ⟨1, by simp⟩⟩
    let x : H := e ξW
    have hx_norm : ‖x‖ = ‖ξ‖ := by rw [e.norm_map]; rfl
    have hx_ne : x ≠ 0 := fun hx ↦ hξ0 (norm_eq_zero.mp (hx_norm ▸ norm_eq_zero.mpr hx))
    let u : H := (‖x‖⁻¹ : ℂ) • x
    have hdisp (g : G) : ‖τ g u - u‖ = ‖π g ξ - ξ‖ / ‖ξ‖ := by
      have hsub_x : τ g x - x = e (σ g ξW - ξW) := by
        rw [ContinuousLinearEquiv.congr_apply]
        change e (σ g (e.symm (e ξW))) - e ξW = e (σ g ξW - ξW); rw [e.symm_apply_apply, map_sub]
      rw [show τ g u - u = (‖x‖⁻¹ : ℂ) • (τ g x - x) by rw [map_smul, smul_sub], norm_smul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, hx_norm, hsub_x, e.norm_map,
        ← Submodule.norm_coe, AddSubgroupClass.coe_sub,
        ContRepresentation.coe_subrepresentation_apply, div_eq_inv_mul]
    have hmem : dispSup τ S u ∈ kazhdanSet G S :=
      ⟨H, inferInstance, inferInstance, inferInstance, τ, hτ_unit, hτ_inv, u,
        norm_smul_inv_norm hx_ne, rfl⟩
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    refine (le_div_iff₀ hξ_pos).mp ((csInf_le (kazhdanSet_bddBelow G S) hmem).trans
      ((dispSup_le_iff hτ_unit S u).mpr ⟨div_nonneg (dispSup_nonneg hπ S ξ) hξ_pos.le,
        fun s hs ↦ (hdisp s).trans_le (div_le_div_of_nonneg_right (norm_sub_le_dispSup hπ hs ξ)
          hξ_pos.le)⟩))

/-- For a finite group `G` and nonempty subset `S ⊆ G`, there exists `s ∈ S` achieving the Kazhdan
lower bound `kazhdanConstant G S * ‖ξ‖ ≤ ‖π s ξ - ξ‖`. -/
theorem exists_mem_kazhdanConstant_mul_norm_le_of_finite {G : Type u} [Group G] [Finite G]
    {S : Set G} (hS : S.Nonempty) {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : π.IsUnitary) (hinv : π.invariants = ⊥) (ξ : V) :
    ∃ s ∈ S, kazhdanConstant G S * ‖ξ‖ ≤ ‖π s ξ - ξ‖ := by
  classical
  have hfin : S.Finite := Set.toFinite S
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
    Finset.exists_max_image hfin.toFinset (fun s ↦ ‖π s ξ - ξ‖) (hfin.toFinset_nonempty.mpr hS)
  refine ⟨s₀, hfin.mem_toFinset.mp hs₀_mem,
    (kazhdanConstant_mul_norm_le_of_finite S π hπ hinv ξ).trans ?_⟩
  exact (dispSup_le_iff hπ S ξ).mpr ⟨norm_nonneg _, fun s hs ↦ hs₀_max s (hfin.mem_toFinset.mpr hs)⟩

private theorem kazhdanConstant_le_image_of_finite {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Group G₂] [Finite G₁] [Nontrivial G₂] (e : G₁ ≃* G₂) (S : Set G₁) :
    kazhdanConstant G₁ S ≤ kazhdanConstant G₂ (e '' S) := by
  refine le_csInf (kazhdanSet_nonempty G₂ (e '' S)) ?_
  rintro r ⟨H, _, _, _, π₂, hπ₂, hinv₂, ξ, hξ1, rfl⟩
  let π₁ : ContRepresentation ℂ G₁ H := π₂.restrict e.toMonoidHom
  have hinv₁ : π₁.invariants = ⊥ := eq_bot_iff.mpr fun v hv ↦ by
    have hv₂ : v ∈ π₂.invariants := fun g₂ ↦ by
      simpa [π₁, ContRepresentation.restrict_apply_apply] using hv (e.symm g₂)
    rwa [hinv₂] at hv₂
  have hbound := kazhdanConstant_mul_norm_le_of_finite S π₁ (hπ₂.restrict e.toMonoidHom) hinv₁ ξ
  rw [hξ1, mul_one] at hbound; exact hbound.trans_eq (by rw [Set.image_image]; rfl)

/-- Group isomorphisms between finite groups across arbitrary universes preserve
`Group.kazhdanConstant`. -/
theorem _root_.MulEquiv.kazhdanConstant_image_of_finite {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Group G₂] [Finite G₁] (e : G₁ ≃* G₂) (S : Set G₁) :
    Group.kazhdanConstant G₂ (e '' S) = Group.kazhdanConstant G₁ S := by
  have : Finite G₂ := Finite.of_equiv G₁ e.toEquiv
  rcases subsingleton_or_nontrivial G₁ with hsub | hnt
  · have : Subsingleton G₂ := e.toEquiv.symm.subsingleton
    simp [Group.kazhdanConstant_of_subsingleton]
  · have : Nontrivial G₂ := e.toEquiv.symm.nontrivial
    have himg : e.symm '' (e '' S) = S := (Set.image_image _ _ _).trans (by simp)
    have hsymm := Group.kazhdanConstant_le_image_of_finite e.symm (e '' S); rw [himg] at hsymm
    exact le_antisymm hsymm (Group.kazhdanConstant_le_image_of_finite e S)

/-- For every nontrivial finite group `G`, `√2 ≤ Group.kazhdanConstant G Set.univ`. -/
theorem sqrt_two_le_kazhdanConstant_univ (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    √2 ≤ kazhdanConstant G Set.univ := by
  classical
  let := Fintype.ofFinite G
  refine le_csInf (kazhdanSet_nonempty G Set.univ) ?_
  rintro r ⟨H, _, _, _, π, hπ, hinv, ξ, hξ1, rfl⟩
  have hw_inv : ∑ g : G, π g ξ = 0 := by
    have hmem := ContRepresentation.sum_orbit_mem_invariants π ξ
    rwa [hinv, Submodule.mem_bot] at hmem
  have hsum_re : ∑ g : G, RCLike.re ⟪π g ξ, ξ⟫_ℂ = 0 := by
    rw [← map_sum, ← sum_inner, hw_inv, inner_zero_left, map_zero]
  have hterm (g : G) : ‖π g ξ - ξ‖ ^ 2 = 2 - 2 * RCLike.re ⟪π g ξ, ξ⟫_ℂ := by
    have hsq := norm_sub_sq (𝕜 := ℂ) (π g ξ) ξ; rw [hπ.norm_map, hξ1] at hsq; linarith
  have hsum_sq : ∑ g : G, ‖π g ξ - ξ‖ ^ 2 = 2 * (Fintype.card G : ℝ) := by
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_re, mul_zero, sub_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let M : ℝ := dispSup π Set.univ ξ
  have hM_nonneg : 0 ≤ M := dispSup_nonneg hπ Set.univ ξ
  have hsum_le : ∑ g : G, ‖π g ξ - ξ‖ ^ 2 ≤ (Fintype.card G : ℝ) * M ^ 2 :=
    (Finset.sum_le_sum fun g _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_dispSup hπ (Set.mem_univ g) ξ) 2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hcard_pos : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  change √2 ≤ M; rw [← Real.sqrt_sq hM_nonneg]; exact Real.sqrt_le_sqrt (by nlinarith)

/-- Word-power bound `(1 / n) * kazhdanConstant G (S ^ n) ≤ kazhdanConstant G S` for `0 < n`. -/
theorem div_kazhdanConstant_pow_le {G : Type u} [Group G] (S : Set G) {n : ℕ} (hn : 0 < n) :
    (1 / (n : ℝ)) * kazhdanConstant G (S ^ n) ≤ kazhdanConstant G S := by
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · simp [kazhdanConstant_of_subsingleton]
  · have hpow_disp : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (ξ : H) (k : ℕ),
        ∀ g ∈ S ^ k, ‖π g ξ - ξ‖ ≤ (k : ℝ) * dispSup π S ξ := by
      intro H _ _ π hπ ξ k; induction k with
      | zero => intro g hg; rw [pow_zero, Set.mem_one] at hg; subst hg; simp
      | succ k ih =>
        intro g hg; rw [pow_succ, Set.mem_mul] at hg; obtain ⟨a, ha, b, hb, rfl⟩ := hg
        have htri : ‖π (a * b) ξ - ξ‖ ≤ ‖π b ξ - ξ‖ + ‖π a ξ - ξ‖ := by
          rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ← sub_add_sub_cancel (π a (π b ξ)) (π a ξ) ξ]
          exact (norm_add_le _ _).trans_eq (by rw [← map_sub, hπ.norm_map, add_comm])
        push_cast; linarith [ih a ha, norm_sub_le_dispSup hπ hb ξ]
    refine le_csInf (kazhdanSet_nonempty G S) ?_
    rintro _ ⟨H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, rfl⟩
    rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact (csInf_le (kazhdanSet_bddBelow G (S ^ n)) ⟨H, i1, i2, i3, π, hπ, hinv, ξ, hξ1, rfl⟩).trans
      ((dispSup_le_iff hπ _ _).mpr
        ⟨mul_nonneg (Nat.cast_nonneg n) (dispSup_nonneg hπ S ξ), hpow_disp hπ ξ n⟩)

/-- If a finite group `G` has strictly positive Kazhdan constant with respect to `S`, then `S`
generates `G`. -/
theorem _root_.Subgroup.closure_eq_top_of_kazhdanConstant_pos {G : Type u} [Group G] [Finite G]
    {S : Set G} (hpos : 0 < Group.kazhdanConstant G S) : Subgroup.closure S = ⊤ := by
  classical
  by_contra hne
  let K : Subgroup G := Subgroup.closure S
  have hnot_top : ¬ ∀ g : G, g ∈ K := fun hall ↦ hne (eq_top_iff.mpr fun g _ ↦ hall g)
  push Not at hnot_top; obtain ⟨g₀, hg₀⟩ := hnot_top
  let := Fintype.ofFinite G
  let φ : G →* Equiv.Perm G := MulAction.toPermHom G G
  let ρ := ContRepresentation.ofPerm φ
  have hρ : ρ.IsUnitary := ContRepresentation.isUnitary_ofPerm φ
  let cG : ℂ := (Fintype.card G : ℂ); let cK : ℂ := (Fintype.card K : ℂ)
  let v : EuclideanSpace ℂ G := WithLp.toLp 2 fun x ↦ (if x ∈ K then cG else 0) - cK
  have hv_sum : ∑ x : G, v x = 0 := by
    change ∑ x : G, ((if x ∈ K then cG else 0) - cK) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
    dsimp only [cG, cK]; ring
  have hv_orth : v ∈ ρ.invariantsᗮ := ContRepresentation.mem_invariantsOrthogonal_ofPerm
    (fun x y ↦ ⟨y * x⁻¹, by change (y * x⁻¹) * x = y; group⟩) hv_sum
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h2 := congrArg (fun u : EuclideanSpace ℂ G ↦ u g₀) hv0
    change (if g₀ ∈ K then cG else 0) - cK = 0 at h2; simp [hg₀, cK] at h2
  have hv_fix : ∀ s ∈ S, ρ s v = v := fun s hs ↦ by
    have hsK : s⁻¹ ∈ K := K.inv_mem (Subgroup.subset_closure hs)
    ext x; rw [ContRepresentation.ofPerm_apply_apply]
    have hmem : (φ s)⁻¹ x ∈ K ↔ x ∈ K := by rw [← map_inv]; exact K.mul_mem_cancel_left hsK
    change (if (φ s)⁻¹ x ∈ K then cG else 0) - cK = (if x ∈ K then cG else 0) - cK
    rw [if_congr hmem rfl rfl]
  let σ := hρ.invariantsOrthogonal; let v' : ρ.invariantsᗮ := ⟨v, hv_orth⟩
  have hv'_pos : 0 < ‖v'‖ := norm_pos_iff.mpr fun h ↦ hv_ne (congrArg Subtype.val h)
  have hdisp0 : Group.dispSup σ S v' ≤ 0 :=
    (Group.dispSup_le_iff hρ.isUnitary_invariantsOrthogonal S v').mpr ⟨le_rfl, fun s hs ↦ by
      rw [← Submodule.norm_coe, AddSubgroupClass.coe_sub,
        ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply, hv_fix s hs, sub_self,
        norm_zero]⟩
  nlinarith [(Group.kazhdanConstant_mul_norm_le_of_finite S σ
    hρ.isUnitary_invariantsOrthogonal hρ.invariants_invariantsOrthogonal v').trans hdisp0]

/-! ### Almost-invariant projection, subgroup, quotient & semidirect product inequalities -/

/-- **Almost-invariant projection lemma.** In any unitary representation `π` of a finite group `G`
with `0 < Group.kazhdanConstant G S`, every `(S, ε)`-almost-invariant vector `ξ` lies within
distance `(ε / Group.kazhdanConstant G S) * ‖ξ‖` of `π.invariants`. -/
theorem _root_.ContRepresentation.IsAlmostInvariant.exists_invariant_norm_sub_lt
    {G : Type u} [Group G] [Finite G] {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) {S : Set G} {ε : ℝ} {ξ : V}
    (hξ : π.IsAlmostInvariant S ε ξ) (hκ : 0 < Group.kazhdanConstant G S) :
    ∃ ξ₁ ∈ π.invariants, ‖ξ - ξ₁‖ < (ε / Group.kazhdanConstant G S) * ‖ξ‖ := by
  classical
  let := Fintype.ofFinite G
  have hS : S.Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦ by simp [h] at hκ
  let ξ₁ : V := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g ξ
  have hξ₁_inv : ξ₁ ∈ π.invariants :=
    π.invariants.smul_mem _ (ContRepresentation.sum_orbit_mem_invariants π ξ)
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hξ₂_orth : ξ - ξ₁ ∈ π.invariantsᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    rw [inner_sub_right, inner_smul_right, inner_sum]
    simp_rw [show ∀ g : G, ⟪w, π g ξ⟫_ℂ = ⟪w, ξ⟫_ℂ from fun g ↦ by rw [hπ.inner_map_right, hw g⁻¹],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne, sub_self]
  let σ := hπ.invariantsOrthogonal; let ξ₂ : π.invariantsᗮ := ⟨ξ - ξ₁, hξ₂_orth⟩
  obtain ⟨s, hs, hle⟩ := Group.exists_mem_kazhdanConstant_mul_norm_le_of_finite hS σ
    hπ.isUnitary_invariantsOrthogonal hπ.invariants_invariantsOrthogonal ξ₂
  have hdisp_eq : ‖σ s ξ₂ - ξ₂‖ = ‖π s ξ - ξ‖ := by
    rw [← Submodule.norm_coe, AddSubgroupClass.coe_sub,
      ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply]
    change ‖π s (ξ - ξ₁) - (ξ - ξ₁)‖ = ‖π s ξ - ξ‖
    rw [map_sub, hξ₁_inv s, sub_sub_sub_cancel_right]
  refine ⟨ξ₁, hξ₁_inv, ?_⟩; rw [div_mul_eq_mul_div, lt_div_iff₀ hκ, mul_comm]
  exact hle.trans_lt (hdisp_eq.trans_lt (hξ s hs))

/-- **Uniform almost-invariance upgrade.** If `0 < Group.kazhdanConstant G S`, every
`(S, ε)`-almost-invariant vector in a unitary representation of a finite group `G` is
`(Set.univ, 2 * (ε / Group.kazhdanConstant G S))`-almost-invariant. -/
theorem _root_.ContRepresentation.IsAlmostInvariant.univ_of_kazhdanConstant_pos
    {G : Type u} [Group G] [Finite G] {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) {S : Set G} {ε : ℝ} {ξ : V}
    (hξ : π.IsAlmostInvariant S ε ξ) (hκ : 0 < Group.kazhdanConstant G S) :
    π.IsAlmostInvariant Set.univ (2 * (ε / Group.kazhdanConstant G S)) ξ := by
  obtain ⟨ξ₁, hξ₁_inv, hξ₁_lt⟩ := hξ.exists_invariant_norm_sub_lt hπ hκ
  intro g _
  refine ((congrArg norm (show π g ξ - ξ = π g (ξ - ξ₁) - (ξ - ξ₁) by
    rw [map_sub, hξ₁_inv g, sub_sub_sub_cancel_right])).trans_le (norm_sub_le _ _)).trans_lt ?_
  rw [hπ.norm_map]; linarith

/-- **Subgroup restriction inequality.** For any subgroup `H ≤ G` of a finite group `G` and subset
`S ⊆ G`, `(1 / 2) * kazhdanConstant G (S ∪ H) * kazhdanConstant H (S ∩ H) ≤ kazhdanConstant G S`. -/
theorem kazhdanConstant_subgroup_inter_union_le
    {G : Type u} [Group G] [Finite G] (H : Subgroup G) (S : Set G) :
    (1 / 2) * kazhdanConstant G (S ∪ (H : Set G)) * kazhdanConstant H (Subtype.val ⁻¹' S) ≤
      kazhdanConstant G S := by
  set κ₁ : ℝ := kazhdanConstant G (S ∪ (H : Set G))
  set κ₂ : ℝ := kazhdanConstant H (Subtype.val ⁻¹' S)
  have hκ₁_nn : 0 ≤ κ₁ := kazhdanConstant_nonneg _ _
  have hκ₂_nn : 0 ≤ κ₂ := kazhdanConstant_nonneg _ _
  rcases eq_or_lt_of_le hκ₁_nn with hκ₁0 | hκ₁_pos
  · rw [← hκ₁0]; simpa using kazhdanConstant_nonneg G S
  rcases eq_or_lt_of_le hκ₂_nn with hκ₂0 | hκ₂_pos
  · rw [← hκ₂0]; simpa using kazhdanConstant_nonneg G S
  have : Nontrivial G := by
    rcases subsingleton_or_nontrivial G with hsub | hnt
    · exact absurd (kazhdanConstant_of_subsingleton G _) hκ₁_pos.ne'
    · exact hnt
  refine le_csInf (kazhdanSet_nonempty G S) ?_
  rintro _ ⟨V, _, _, _, π, hπ, hinv, ξ, hξ1, rfl⟩
  by_contra! hlt; change dispSup π S ξ < (1 / 2) * κ₁ * κ₂ at hlt
  let ε : ℝ := (dispSup π S ξ + (1 / 2) * κ₁ * κ₂) / 2
  have hr_lt : dispSup π S ξ < ε := by dsimp only [ε]; linarith
  have hε_pos : 0 < ε := (dispSup_nonneg hπ S ξ).trans_lt hr_lt
  have hξS : π.IsAlmostInvariant S ε ξ := fun s hs ↦ by
    rw [hξ1, mul_one]; exact (norm_sub_le_dispSup hπ hs ξ).trans_lt hr_lt
  have hξH : (π.restrict H.subtype).IsAlmostInvariant Set.univ (2 * (ε / κ₂)) ξ :=
    ContRepresentation.IsAlmostInvariant.univ_of_kazhdanConstant_pos
      (hπ.restrict H.subtype) (fun h hh ↦ hξS (h : G) hh) hκ₂_pos
  have hκ₂_le : κ₂ ≤ 2 := kazhdanConstant_le_two H _
  have hε_le : ε ≤ 2 * (ε / κ₂) := by rw [mul_div_assoc', le_div_iff₀ hκ₂_pos]; nlinarith
  have hξ_union : π.IsAlmostInvariant (S ∪ (H : Set G)) (2 * (ε / κ₂)) ξ := by
    rintro g (hgS | hgH)
    · exact (hξS.mono_eps hε_le) g hgS
    · exact hξH ⟨g, hgH⟩ (Set.mem_univ _)
  have hSU_ne : (S ∪ (H : Set G)).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun h ↦ hκ₁_pos.ne' (by simp [κ₁, h])
  obtain ⟨g, hg, hbound⟩ := exists_mem_kazhdanConstant_mul_norm_le_of_finite hSU_ne π hπ hinv ξ
  have hlt_g : κ₁ * ‖ξ‖ < (2 * (ε / κ₂)) * ‖ξ‖ := hbound.trans_lt (hξ_union g hg)
  rw [hξ1, mul_one, mul_one, mul_div_assoc', lt_div_iff₀ hκ₂_pos] at hlt_g
  dsimp only [ε] at hlt_g; linarith

/-- **Normal quotient inequality.** For any normal subgroup `N ◁ G` of a finite group `G` and
subset `S ⊆ G`, `(1 / 4) * kazhdanConstant (G ⧸ N) (mk '' S) ≤ kazhdanConstant G (S ∪ N)`. -/
theorem kazhdanConstant_quotient_le
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (S : Set G) :
    (1 / 4) * kazhdanConstant (G ⧸ N) (QuotientGroup.mk '' S) ≤
      kazhdanConstant G (S ∪ (N : Set G)) := by
  set κQ : ℝ := kazhdanConstant (G ⧸ N) (QuotientGroup.mk '' S)
  have hκQ_nn : 0 ≤ κQ := kazhdanConstant_nonneg _ _
  rcases eq_or_lt_of_le hκQ_nn with hκQ0 | hκQ_pos
  · rw [← hκQ0]; simpa using kazhdanConstant_nonneg G _
  have : Nontrivial G := by
    rcases subsingleton_or_nontrivial G with hsub | hnt
    · have : Subsingleton (G ⧸ N) := Function.Surjective.subsingleton QuotientGroup.mk_surjective
      exact absurd (kazhdanConstant_of_subsingleton (G ⧸ N) _) hκQ_pos.ne'
    · exact hnt
  refine le_csInf (kazhdanSet_nonempty G (S ∪ (N : Set G))) ?_
  rintro r ⟨V, _, _, _, π, hπ, hinv, ξ, hξ1, rfl⟩; by_contra! hlt
  let ε : ℝ := (1 / 4) * κQ
  have hκQ_le : κQ ≤ 2 := kazhdanConstant_le_two (G ⧸ N) _
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le_half : ε ≤ 1 / 2 := by dsimp only [ε]; linarith
  have hξ_union : π.IsAlmostInvariant (S ∪ (N : Set G)) ε ξ := fun g hg ↦ by
    rw [hξ1, mul_one]; exact (norm_sub_le_dispSup hπ hg ξ).trans_lt hlt
  have hex_N : ∃ (ξ₁ : V) (ε' : ℝ),
      ξ₁ ∈ (π.restrict N.subtype).invariants ∧ 0 < ε' ∧ ε' < (3 / 4) * ε ∧ ‖ξ - ξ₁‖ < ε' := by
    rcases subsingleton_or_nontrivial N with hsubN | hntN
    · refine ⟨ξ, ε / 2, fun n ↦ ?_, by positivity, by linarith, by simp [hε_pos]⟩
      rw [Subsingleton.elim n 1, map_one]; rfl
    · have hκN_gt : (4 : ℝ) / 3 < kazhdanConstant N Set.univ :=
        ((Real.lt_sqrt (by norm_num)).mpr (by norm_num : ((4 : ℝ) / 3) ^ 2 < 2)).trans_le
          (sqrt_two_le_kazhdanConstant_univ N)
      have hκN_pos : 0 < kazhdanConstant N Set.univ := by linarith
      have hξN : (π.restrict N.subtype).IsAlmostInvariant Set.univ ε ξ :=
        fun n _ ↦ hξ_union (n : G) (Or.inr n.property)
      obtain ⟨ξ₁, hξ₁_inv, hξ₁_lt⟩ :=
        hξN.exists_invariant_norm_sub_lt (hπ.restrict N.subtype) hκN_pos
      rw [hξ1, mul_one] at hξ₁_lt
      exact ⟨ξ₁, ε / kazhdanConstant N Set.univ, hξ₁_inv, div_pos hε_pos hκN_pos,
        (div_lt_iff₀ hκN_pos).mpr (by nlinarith), hξ₁_lt⟩
  obtain ⟨ξ₁, ε', hξ₁_inv, _, hε'_lt, hξ₁_dist⟩ := hex_N
  let W := (π.restrict N.subtype).invariants
  let πQ : ContRepresentation ℂ (G ⧸ N) W := π.quotientToInvariants N
  have hπQ_unit : πQ.IsUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun q w ↦
    QuotientGroup.induction_on q fun g ↦ by
      rw [← Submodule.norm_coe, ContRepresentation.coe_quotientToInvariants_mk_apply,
        hπ.norm_map, Submodule.norm_coe]
  have hπQ_inv : πQ.invariants = ⊥ := eq_bot_iff.mpr fun w hw ↦ Subtype.ext <| by
    have hwG : (w : V) ∈ π.invariants := fun g ↦ by
      have hg := congrArg Subtype.val (hw (QuotientGroup.mk g))
      rwa [ContRepresentation.coe_quotientToInvariants_mk_apply] at hg
    rwa [hinv, Submodule.mem_bot] at hwG
  let ξ₁W : W := ⟨ξ₁, hξ₁_inv⟩
  have hnorm_ξ₁ : 1 - ε' < ‖ξ₁W‖ := by
    have htri := (congrArg norm (show ξ = ξ₁ + (ξ - ξ₁) by abel)).trans_le (norm_add_le _ _)
    linarith [show ‖ξ₁W‖ = ‖ξ₁‖ from rfl]
  have hnum_lt : ε + 2 * ε' < κQ * (1 - ε') := by
    rw [show κQ = 4 * ε by dsimp only [ε]; ring]; nlinarith
  have hξ₁Q : ∀ q ∈ QuotientGroup.mk '' S, ‖πQ q ξ₁W - ξ₁W‖ < κQ * ‖ξ₁W‖ := by
    rintro _ ⟨s, hs, rfl⟩
    have htri : ‖π s ξ₁ - ξ₁‖ ≤ ‖π s ξ - ξ‖ + 2 * ‖ξ - ξ₁‖ := by
      have h1 := (congrArg norm (show π s ξ₁ - ξ₁ = (π s (ξ₁ - ξ) + (π s ξ - ξ)) + (ξ - ξ₁) by
        rw [map_sub]; abel)).trans_le (norm_add_le _ _)
      have h2 := norm_add_le (π s (ξ₁ - ξ)) (π s ξ - ξ)
      rw [hπ.norm_map, norm_sub_rev ξ₁ ξ] at h2; linarith
    have hs_lt : ‖π s ξ - ξ‖ < ε := by simpa [hξ1] using hξ_union s (Or.inl hs)
    rw [← Submodule.norm_coe, AddSubgroupClass.coe_sub,
      ContRepresentation.coe_quotientToInvariants_mk_apply]
    exact (htri.trans_lt (by linarith)).trans
      (hnum_lt.trans (mul_lt_mul_of_pos_left hnorm_ξ₁ hκQ_pos))
  have hQS_ne : (QuotientGroup.mk '' S : Set (G ⧸ N)).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun h ↦ hκQ_pos.ne' (by simp [κQ, h])
  obtain ⟨q, hq, hbound⟩ :=
    exists_mem_kazhdanConstant_mul_norm_le_of_finite hQS_ne πQ hπQ_unit hπQ_inv ξ₁W
  exact (hξ₁Q q hq).not_ge hbound

end Group

/-- **Semidirect-product Kazhdan constant lower bound.** For finite groups `N` and `H`, an action
`φ : H →* MulAut N`, and subsets `S ⊆ N` and `T ⊆ H`, the Kazhdan constant of `N ⋊[φ] H` on
`inl '' S ∪ inr '' T` is at least `(√2 / 48) * kazhdanConstant N (S ^ H) * kazhdanConstant H T`. -/
theorem SemidirectProduct.kazhdanConstant_union_ge
    {N : Type u} {H : Type v} [Group N] [Group H] [Finite N] [Finite H]
    (φ : H →* MulAut N) (S : Set N) (T : Set H) :
    (√2 / 48) * Group.kazhdanConstant N {y | ∃ s ∈ S, ∃ h : H, y = φ h s} *
      Group.kazhdanConstant H T ≤
      Group.kazhdanConstant (N ⋊[φ] H)
        (SemidirectProduct.inl '' S ∪ SemidirectProduct.inr '' T) := by
  let G := N ⋊[φ] H
  have : Finite G := Finite.of_equiv (N × H) SemidirectProduct.equivProd.symm
  let SH : Set N := {y | ∃ s ∈ S, ∃ h : H, y = φ h s}
  let R : Set G := SemidirectProduct.inl '' S ∪ SemidirectProduct.inr '' T
  rcases subsingleton_or_nontrivial H with hsubH | hntH
  · rw [Group.kazhdanConstant_of_subsingleton H T, mul_zero]; exact Group.kazhdanConstant_nonneg G R
  let H_sub : Subgroup G := (SemidirectProduct.inr : H →* G).range
  let N_sub : Subgroup G := (SemidirectProduct.inl : N →* G).range
  have hN_eq : N_sub = (SemidirectProduct.rightHom : G →* H).ker :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  have : N_sub.Normal := by rw [hN_eq]; infer_instance
  have hstep1 := Group.kazhdanConstant_subgroup_inter_union_le H_sub R
  let eH : H ≃* H_sub := MonoidHom.ofInjective SemidirectProduct.inr_injective
  have hκH_le : Group.kazhdanConstant H T ≤ Group.kazhdanConstant H_sub (Subtype.val ⁻¹' R) := by
    rw [← MulEquiv.kazhdanConstant_image_of_finite eH T]; refine Group.kazhdanConstant_mono ?_
    rintro _ ⟨t, ht, rfl⟩; exact Or.inr ⟨t, ht, rfl⟩
  let A : Set G := SemidirectProduct.inl '' S ∪ (H_sub : Set G)
  have hκ_SUH : Group.kazhdanConstant G A ≤ Group.kazhdanConstant G (R ∪ (H_sub : Set G)) :=
    Group.kazhdanConstant_mono fun _ hg ↦ hg.elim (Or.inl ∘ Or.inl) Or.inr
  let S' : Set G := SemidirectProduct.inl '' SH ∪ (H_sub : Set G)
  have hpow3_sub : S' ⊆ A ^ 3 := by
    have h1_mem : (1 : G) ∈ A := Or.inr H_sub.one_mem
    rintro g (⟨y, ⟨s, hs, h, rfl⟩, rfl⟩ | hgH)
    · rw [SemidirectProduct.inl_aut, pow_succ, pow_succ, pow_one]
      exact Set.mul_mem_mul (Set.mul_mem_mul (Or.inr ⟨h, rfl⟩) (Or.inl ⟨s, hs, rfl⟩))
        (Or.inr ⟨h⁻¹, rfl⟩)
    · rw [pow_succ, pow_succ, pow_one]
      simpa using Set.mul_mem_mul (Set.mul_mem_mul (Or.inr hgH) h1_mem) h1_mem
  have hstep2 : (1 / 3) * Group.kazhdanConstant G S' ≤ Group.kazhdanConstant G A :=
    (mul_le_mul_of_nonneg_left (Group.kazhdanConstant_mono hpow3_sub) (by positivity)).trans
      (by simpa using Group.div_kazhdanConstant_pow_le A (n := 3) (by omega))
  have hstep3 := Group.kazhdanConstant_subgroup_inter_union_le N_sub S'
  let eN : N ≃* N_sub := MonoidHom.ofInjective SemidirectProduct.inl_injective
  have hκN_le : Group.kazhdanConstant N SH ≤ Group.kazhdanConstant N_sub (Subtype.val ⁻¹' S') := by
    rw [← MulEquiv.kazhdanConstant_image_of_finite eN SH]; refine Group.kazhdanConstant_mono ?_
    rintro _ ⟨y, hy, rfl⟩; exact Or.inl ⟨y, hy, rfl⟩
  have hκ_HN : Group.kazhdanConstant G ((H_sub : Set G) ∪ (N_sub : Set G)) ≤
      Group.kazhdanConstant G (S' ∪ (N_sub : Set G)) :=
    Group.kazhdanConstant_mono fun _ hg ↦ hg.elim (Or.inl ∘ Or.inr) Or.inr
  have hstep4 := Group.kazhdanConstant_quotient_le N_sub (H_sub : Set G)
  have hQ_univ : (QuotientGroup.mk '' (H_sub : Set G) : Set (G ⧸ N_sub)) = Set.univ := by
    ext q; simp only [Set.mem_image, Set.mem_univ, iff_true]
    exact QuotientGroup.induction_on q fun x ↦ ⟨SemidirectProduct.inr x.right, ⟨x.right, rfl⟩, by
      rw [QuotientGroup.eq, hN_eq, MonoidHom.mem_ker, map_mul, map_inv,
        SemidirectProduct.rightHom_inr, SemidirectProduct.rightHom_eq_right, inv_mul_cancel]⟩
  have : Nontrivial (G ⧸ N_sub) := by
    obtain ⟨h₁, h₂, hne⟩ := exists_pair_ne H
    refine ⟨QuotientGroup.mk (SemidirectProduct.inr h₁),
      QuotientGroup.mk (SemidirectProduct.inr h₂), fun heq ↦ hne ?_⟩
    rwa [QuotientGroup.eq, hN_eq, MonoidHom.mem_ker, map_mul, map_inv,
      SemidirectProduct.rightHom_inr, SemidirectProduct.rightHom_inr, inv_mul_eq_one] at heq
  have hQ_ge : √2 / 4 ≤ Group.kazhdanConstant G ((H_sub : Set G) ∪ (N_sub : Set G)) := by
    rw [hQ_univ] at hstep4; linarith [Group.sqrt_two_le_kazhdanConstant_univ (G ⧸ N_sub)]
  have hN_nn : 0 ≤ Group.kazhdanConstant N SH := Group.kazhdanConstant_nonneg N SH
  have hH_nn : 0 ≤ Group.kazhdanConstant H T := Group.kazhdanConstant_nonneg H T
  have hc1 : (√2 / 8) * Group.kazhdanConstant N SH ≤ Group.kazhdanConstant G S' := by
    have h2 := mul_le_mul (by linarith [hQ_ge.trans hκ_HN] : (1 / 2) * (√2 / 4) ≤
        (1 / 2) * Group.kazhdanConstant G (S' ∪ (N_sub : Set G)))
      hκN_le hN_nn (mul_nonneg (by positivity) (Group.kazhdanConstant_nonneg _ _))
    linarith
  have hc3 := mul_le_mul (by linarith : (1 / 2) * ((√2 / 24) * Group.kazhdanConstant N SH) ≤
      (1 / 2) * Group.kazhdanConstant G (R ∪ (H_sub : Set G)))
    hκH_le hH_nn (mul_nonneg (by positivity) (Group.kazhdanConstant_nonneg _ _))
  linarith

/-! ### Unmarked base-case and sharpness witnesses on `Equiv.Perm (Fin n)` -/

namespace Group

/-- Exact evaluation on `Equiv.Perm (Fin 2)`: the single transposition `Equiv.swap 0 1` achieves
the maximal Kazhdan constant `2` and generates the full symmetric group. -/
theorem kazhdanConstant_perm_fin_two :
    kazhdanConstant (Equiv.Perm (Fin 2)) {Equiv.swap 0 1} = 2 ∧
      Subgroup.closure ({Equiv.swap 0 1} : Set (Equiv.Perm (Fin 2))) = ⊤ := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have : Nontrivial (Equiv.Perm (Fin 2)) :=
    ⟨⟨τ, 1, fun h ↦ by simpa [τ] using congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h⟩⟩
  have hperm_cases : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = τ := fun σ ↦ by fin_cases σ <;> decide
  have hkaz : kazhdanConstant (Equiv.Perm (Fin 2)) {τ} = 2 := by
    refine le_antisymm (kazhdanConstant_le_two _ _)
      (le_csInf (kazhdanSet_nonempty (Equiv.Perm (Fin 2)) {τ}) ?_)
    rintro r ⟨H, _, _, _, π, hπ, hinv, ξ, hξ1, rfl⟩
    have hw_inv : (ξ + π τ ξ) ∈ π.invariants := fun σ ↦ by
      rcases hperm_cases σ with rfl | rfl
      · simp
      · rw [map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          Equiv.swap_mul_self, map_one, one_apply_eq_self, add_comm]
    rw [hinv, Submodule.mem_bot] at hw_inv
    have hdisp : ‖π τ ξ - ξ‖ = 2 := by
      rw [show π τ ξ - ξ = (-2 : ℂ) • ξ by rw [eq_neg_of_add_eq_zero_right hw_inv]; module,
        norm_smul, hξ1, mul_one]; norm_num
    exact hdisp ▸ norm_sub_le_dispSup hπ (Set.mem_singleton τ) ξ
  exact ⟨hkaz, Subgroup.closure_eq_top_of_kazhdanConstant_pos (by rw [hkaz]; norm_num)⟩

/-- Degenerate base case: for `n < 2`, `Equiv.Perm (Fin n)` is a subsingleton, so its Kazhdan
constant vanishes for every subset `S`. -/
theorem kazhdanConstant_perm_eq_zero_of_lt_two {n : ℕ} (hn : n < 2)
    (S : Set (Equiv.Perm (Fin n))) : kazhdanConstant (Equiv.Perm (Fin n)) S = 0 := by
  have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  exact kazhdanConstant_of_subsingleton (Equiv.Perm (Fin n)) S

/-- **Coxeter-cycle generator decay on `Equiv.Perm (Fin n)`.** For every `n ≥ 2`, the classical
two-element generating set `{Equiv.swap 0 1, finRotate n}` of `Equiv.Perm (Fin n)` has Kazhdan
constant at most `2 * Real.pi / n`. -/
theorem kazhdanConstant_perm_swap_finRotate_le {n : ℕ} (hn : 2 ≤ n) :
    kazhdanConstant (Equiv.Perm (Fin n))
      {Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, finRotate n} ≤ 2 * Real.pi / (n : ℝ) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have : Nonempty (Fin n) := ⟨i₀⟩
  let s₀ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁; let c : Equiv.Perm (Fin n) := finRotate n
  let θ : ℝ := 2 * Real.pi / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hθ_nonneg : 0 ≤ θ := by positivity
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by simp only [ζ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hζ_pow_n : ζ ^ n = 1 := by
    rw [← Complex.exp_natCast_mul]
    have hn_ne_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (n : ℂ) * (Complex.I * (θ : ℂ)) = 2 * Real.pi * Complex.I by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]; field_simp [hn_ne_c], Complex.exp_two_pi_mul_I]
  have hζ_ne_one : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hinv : (1 : ℂ) / (n : ℂ) = (m : ℂ) := mul_right_cancel₀ hpiI <|
      (by simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.ofReal_natCast]; ring :
          (1 / (n : ℂ)) * (2 * Real.pi * Complex.I) = Complex.I * (θ : ℂ)).trans hm
    have hmn : (m : ℂ) * (n : ℂ) = 1 := by
      rw [← hinv, div_mul_cancel₀ 1 (Nat.cast_ne_zero.mpr (by omega))]
    have hmn_int : m * (n : ℤ) = 1 := by exact_mod_cast (by simpa using hmn : ((m * n : ℤ) : ℂ) = 1)
    have : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨m, by linarith⟩
    omega
  have hζ_sub_le : ‖ζ - 1‖ ≤ θ := by
    simpa [ζ, Real.norm_eq_abs, abs_of_nonneg hθ_nonneg] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  let φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n) := MonoidHom.id _
  let ρ := ContRepresentation.ofPerm φ
  have hρ : ρ.IsUnitary := ContRepresentation.isUnitary_ofPerm φ
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun k : Fin n ↦ ζ ^ (k : ℕ)
  have hv_sum : ∑ k : Fin n, v k = 0 := by
    change ∑ k : Fin n, ζ ^ (k : ℕ) = 0; rw [Fin.sum_univ_eq_sum_range (fun m ↦ ζ ^ m) n]
    exact (mul_eq_zero.mp (by rw [geom_sum_mul, hζ_pow_n, sub_self])).resolve_right
      (sub_ne_zero.mpr hζ_ne_one)
  have hv_orth : v ∈ ρ.invariantsᗮ := ContRepresentation.mem_invariantsOrthogonal_ofPerm
    (fun i j ↦ ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩) hv_sum
  have hv_norm_sq : ‖v‖ ^ 2 = (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [show ∀ k : Fin n, ‖v k‖ ^ 2 = 1 from fun k ↦ by
      change ‖ζ ^ (k : ℕ)‖ ^ 2 = 1; rw [norm_pow, hζ_norm, one_pow, one_pow]]; simp
  have hv_pos : 0 < ‖v‖ := by by_contra! hle; have := le_antisymm hle (norm_nonneg v); nlinarith
  have hc_disp : ‖ρ c v - v‖ ≤ θ * ‖v‖ := by
    have hsq : ‖ρ c v - v‖ ^ 2 = (n : ℝ) * ‖ζ - 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, show ∑ k : Fin n, ‖(ρ c v - v) k‖ ^ 2 =
          ∑ k : Fin n, ‖v (c⁻¹ k) - v k‖ ^ 2 from Finset.sum_congr rfl fun k _ ↦ by
        change ‖ρ c v k - v k‖ ^ 2 = _; rw [ContRepresentation.ofPerm_apply_apply]; rfl,
        ← Equiv.sum_comp c]
      have hstep : ∀ k : Fin n, ‖v (c⁻¹ (c k)) - v (c k)‖ ^ 2 = ‖ζ - 1‖ ^ 2 := fun k ↦ by
        rw [show c⁻¹ (c k) = k from c.symm_apply_apply k]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hrot : v (finRotate (m + 1) k) = ζ * v k := by
          change ζ ^ (finRotate (m + 1) k : ℕ) = ζ * ζ ^ (k : ℕ); rw [coe_finRotate]
          split_ifs with hlast
          · subst hlast; change ζ ^ 0 = ζ * ζ ^ m; rw [pow_zero, ← pow_succ']; exact hζ_pow_n.symm
          · rw [pow_succ']
        change ‖v k - v (finRotate (m + 1) k)‖ ^ 2 = ‖ζ - 1‖ ^ 2
        rw [hrot, show v k - ζ * v k = -(ζ - 1) * v k by ring, norm_mul, norm_neg,
          show ‖v k‖ = 1 by change ‖ζ ^ (k : ℕ)‖ = 1; rw [norm_pow, hζ_norm, one_pow], mul_one]
      simp_rw [hstep]; simp
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hθ_nonneg hv_pos.le)).2
    rw [hsq, mul_pow, hv_norm_sq, mul_comm (θ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ_sub_le 2) hn_pos.le
  have hs₀_disp : ‖ρ s₀ v - v‖ ≤ θ * ‖v‖ := by
    have hi01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    have hs0_inv : (φ s₀)⁻¹ = Equiv.swap i₀ i₁ := Equiv.swap_inv i₀ i₁
    have hsq : ‖ρ s₀ v - v‖ ^ 2 = 2 * ‖ζ - 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_eq_add i₀ i₁ hi01 fun k ⟨hk0, hk1⟩ ↦ by
        change ‖ρ s₀ v k - v k‖ ^ 2 = 0
        rw [ContRepresentation.ofPerm_apply_apply, hs0_inv, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
          sub_self, norm_zero, sq, mul_zero]]
      have h0 : ‖(ρ s₀ v - v) i₀‖ ^ 2 = ‖ζ - 1‖ ^ 2 := by
        change ‖ρ s₀ v i₀ - v i₀‖ ^ 2 = _
        rw [ContRepresentation.ofPerm_apply_apply, hs0_inv, Equiv.swap_apply_left]
        change ‖ζ ^ 1 - ζ ^ 0‖ ^ 2 = _; simp
      have h1 : ‖(ρ s₀ v - v) i₁‖ ^ 2 = ‖ζ - 1‖ ^ 2 := by
        change ‖ρ s₀ v i₁ - v i₁‖ ^ 2 = _
        rw [ContRepresentation.ofPerm_apply_apply, hs0_inv, Equiv.swap_apply_right]
        change ‖ζ ^ 0 - ζ ^ 1‖ ^ 2 = _; rw [pow_zero, pow_one, norm_sub_rev]
      rw [h0, h1, two_mul]
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hθ_nonneg hv_pos.le)).2
    rw [hsq, mul_pow, hv_norm_sq, mul_comm (θ ^ 2)]
    exact (mul_le_mul_of_nonneg_right hn_ge2 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ_sub_le 2) hn_pos.le)
  let σ := hρ.invariantsOrthogonal; let v' : ρ.invariantsᗮ := ⟨v, hv_orth⟩
  have hsup_le : dispSup σ {s₀, c} v' ≤ θ * ‖v‖ :=
    (dispSup_le_iff hρ.isUnitary_invariantsOrthogonal _ _).mpr ⟨mul_nonneg hθ_nonneg hv_pos.le, by
      rintro g (rfl | rfl)
      · simpa [σ, ← Submodule.norm_coe] using hs₀_disp
      · simpa [σ, ← Submodule.norm_coe] using hc_disp⟩
  exact le_of_mul_le_mul_right ((kazhdanConstant_mul_norm_le_of_finite {s₀, c} σ
    hρ.isUnitary_invariantsOrthogonal hρ.invariants_invariantsOrthogonal v').trans hsup_le) hv_pos

end Group

end
