module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.ExtremalLength

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Vertex Extremal Length, Edge-Resistance Comparison, and VEL-Parabolicity

Develops discrete vertex extremal length (He 1999; He–Schramm 1995) on arbitrary simple graphs
`G : SimpleGraph V` in `ℝ≥0∞`: admissible vertex metrics, vertex modulus, vertex extremal length
between vertex subsets and to infinity, VEL-parabolicity, the bounded-conductance comparison with
variational edge resistance (`vertexExtremalLength ≤ 2 C · edgeResistance`), single-finset
propagation for VEL-parabolicity on connected graphs, superadditivity of vertex extremal length
across mutually disjoint separating vertex layers, and the separating-sequence criterion for
VEL-parabolicity, together with concrete examples and counterexamples on `Fin 3` and `ℕ`.

## Main declarations

- `ProbabilityTheory.IsVertexMetricAdmissible`, `ProbabilityTheory.vertexMetricEnergy`,
  `ProbabilityTheory.vertexModulus`, `ProbabilityTheory.vertexExtremalLength`,
  `ProbabilityTheory.vertexModulusToInf`, `ProbabilityTheory.vertexExtremalLengthToInf`,
  `ProbabilityTheory.IsVELParabolic`: vertex metrics, `L^2` vertex energy, vertex modulus,
  vertex extremal length (between sets and to infinity), and VEL-parabolicity.
- `ProbabilityTheory.vertexExtremalLength_le_mul_edgeResistance`,
  `ProbabilityTheory.isExtremalRecurrent_of_isVELParabolic`,
  `ProbabilityTheory.hasLiouvilleProperty_of_isVELParabolic`: bounded-conductance comparison
  between vertex extremal length and edge resistance, and implications from VEL-parabolicity to
  extremal recurrence and the discrete Liouville property.
- `ProbabilityTheory.isVELParabolic_of_exists_finset`,
  `ProbabilityTheory.sum_vertexExtremalLength_le_of_separating`,
  `ProbabilityTheory.isVELParabolic_of_separating_seq`,
  `ProbabilityTheory.isVELParabolic_of_separating_seq_pos`: single-finset propagation for
  VEL-parabolicity, finite superadditivity across separating layers, and the infinite separating
  sequence criteria for VEL-parabolicity.
- `ProbabilityTheory.vertexExtremalLength_fin_three_path`,
  `ProbabilityTheory.isVELParabolic_natPath`, `ProbabilityTheory.not_isVELParabolic_natComplete`:
  concrete examples on `Fin 3` and `ℕ`.
-/

public section

open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Vertex metrics, vertex modulus, vertex extremal length, and VEL-parabolicity -/

section VertexExtremalLengthDefs

/-- An `ℝ≥0∞`-valued vertex metric `η : V → ℝ≥0∞` is **admissible** between `V₁` and `V₂` in
`G : SimpleGraph V` if every `G`-walk `p` from `V₁` to `V₂` has `η`-length
`(p.support.map η).sum` at least `1`. -/
def IsVertexMetricAdmissible {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V)
    (η : V → ℝ≥0∞) : Prop :=
  ∀ u ∈ V₁, ∀ v ∈ V₂, ∀ p : G.Walk u v, 1 ≤ (p.support.map η).sum

theorem isVertexMetricAdmissible_def {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V)
    (η : V → ℝ≥0∞) :
    IsVertexMetricAdmissible G V₁ V₂ η ↔
      ∀ u ∈ V₁, ∀ v ∈ V₂, ∀ p : G.Walk u v, 1 ≤ (p.support.map η).sum := by rfl

theorem isVertexMetricAdmissible_iff {V : Type*} {G : SimpleGraph V} {V₁ V₂ : Set V}
    {η : V → ℝ≥0∞} :
    IsVertexMetricAdmissible G V₁ V₂ η ↔
      ∀ u ∈ V₁, ∀ v ∈ V₂, ∀ p : G.Walk u v, 1 ≤ (p.support.map η).sum := by rfl

/-- Symmetry of `IsVertexMetricAdmissible` upon swapping `V₁` and `V₂`. -/
theorem IsVertexMetricAdmissible.symm {V : Type*} {G : SimpleGraph V} {V₁ V₂ : Set V}
    {η : V → ℝ≥0∞} (hη : IsVertexMetricAdmissible G V₁ V₂ η) :
    IsVertexMetricAdmissible G V₂ V₁ η := by
  intro u hu v hv p
  have hrev := hη v hv u hu p.reverse
  rwa [SimpleGraph.Walk.support_reverse, List.map_reverse, List.sum_reverse] at hrev

/-- Antitone restriction of `IsVertexMetricAdmissible` in `V₁` and `V₂`. -/
theorem IsVertexMetricAdmissible.mono {V : Type*} {G : SimpleGraph V} {V₁ V₁' V₂ V₂' : Set V}
    {η : V → ℝ≥0∞} (hη : IsVertexMetricAdmissible G V₁' V₂' η) (h₁ : V₁ ⊆ V₁')
    (h₂ : V₂ ⊆ V₂') : IsVertexMetricAdmissible G V₁ V₂ η :=
  fun u hu v hv p ↦ hη u (h₁ hu) v (h₂ hv) p

/-- The **`L^2` vertex energy** `∑' v, η(v) ^ 2` of a vertex metric `η : V → ℝ≥0∞`. -/
noncomputable def vertexMetricEnergy {V : Type*} (η : V → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' v : V, (η v) ^ 2

theorem vertexMetricEnergy_def {V : Type*} (η : V → ℝ≥0∞) :
    vertexMetricEnergy η = ∑' v : V, (η v) ^ 2 := by rfl

@[simp, grind =]
theorem vertexMetricEnergy_zero {V : Type*} :
    vertexMetricEnergy (0 : V → ℝ≥0∞) = 0 := by simp [vertexMetricEnergy_def]

private lemma vertexMetricEnergy_smul {V : Type*} (r : ℝ≥0∞) (η : V → ℝ≥0∞) :
    vertexMetricEnergy (fun v ↦ r * η v) = r ^ 2 * vertexMetricEnergy η := by
  rw [vertexMetricEnergy_def, vertexMetricEnergy_def]
  simp_rw [mul_pow, ENNReal.tsum_mul_left]

private lemma vertexMetricEnergy_max_le {V : Type*} (η₁ η₂ : V → ℝ≥0∞) :
    vertexMetricEnergy (fun v ↦ max (η₁ v) (η₂ v)) ≤
      vertexMetricEnergy η₁ + vertexMetricEnergy η₂ := by
  rw [vertexMetricEnergy_def, vertexMetricEnergy_def, vertexMetricEnergy_def, ← tsum_add]
  refine tsum_le_tsum fun v ↦ ?_
  rcases le_total (η₁ v) (η₂ v) with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

private lemma single_le_vertexMetricEnergy {V : Type*} (η : V → ℝ≥0∞) (v : V) :
    (η v) ^ 2 ≤ vertexMetricEnergy η := by
  rw [vertexMetricEnergy_def]; exact le_tsum (fun x ↦ (η x) ^ 2) v

private lemma eq_zero_of_forall_pos_le {x : ℝ≥0∞} (h : ∀ ε : ℝ≥0∞, 0 < ε → x ≤ ε) : x = 0 := by
  by_contra hne
  rcases eq_or_ne x ⊤ with rfl | htop
  · exact absurd (h 1 zero_lt_one) (by simp)
  · exact not_le_of_gt (ENNReal.half_lt_self hne htop)
      (h (x / 2) (ENNReal.div_pos hne (by norm_num)))

private lemma list_sum_map_mono {α : Type*} {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) (l : List α) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => exact add_le_add (h a) ih

private lemma list_sum_map_smul {α : Type*} (r : ℝ≥0∞) (f : α → ℝ≥0∞) (l : List α) :
    (l.map (fun x ↦ r * f x)).sum = r * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_add, ih]

private lemma list_sum_map_finset_sum {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞)
    (l : List α) :
    (l.map (fun x ↦ ∑ i ∈ s, f i x)).sum = ∑ i ∈ s, (l.map (f i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

private lemma walk_support_sum_le_of_sublist {V : Type*} {l₁ l₂ : List V} (hsub : l₁.Sublist l₂)
    (η : V → ℝ≥0∞) : (l₁.map η).sum ≤ (l₂.map η).sum := by
  induction hsub with
  | slnil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; exact ih.trans le_add_self
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add_right ih _

/-- The **vertex modulus** between `V₁` and `V₂` in `G`, defined as the infimum of
`vertexMetricEnergy η = ∑' v, η(v) ^ 2` over all admissible vertex metrics `η`. -/
noncomputable def vertexModulus {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V) : ℝ≥0∞ :=
  sInf (vertexMetricEnergy '' {η | IsVertexMetricAdmissible G V₁ V₂ η})

theorem vertexModulus_def {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V) :
    vertexModulus G V₁ V₂ =
      sInf (vertexMetricEnergy '' {η | IsVertexMetricAdmissible G V₁ V₂ η}) := by rfl

theorem vertexModulus_eq_iInf {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V) :
    vertexModulus G V₁ V₂ =
      ⨅ (η : V → ℝ≥0∞) (_ : IsVertexMetricAdmissible G V₁ V₂ η), vertexMetricEnergy η :=
  sInf_image

/-- Every admissible vertex metric bounds `vertexModulus` above by its energy. -/
theorem vertexModulus_le_of_admissible {V : Type*} {G : SimpleGraph V} {V₁ V₂ : Set V}
    {η : V → ℝ≥0∞} (hη : IsVertexMetricAdmissible G V₁ V₂ η) :
    vertexModulus G V₁ V₂ ≤ vertexMetricEnergy η :=
  sInf_le ⟨η, hη, rfl⟩

/-- Symmetry of `vertexModulus` in `V₁` and `V₂`. -/
theorem vertexModulus_symm {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V) :
    vertexModulus G V₁ V₂ = vertexModulus G V₂ V₁ := by
  rw [vertexModulus_def, vertexModulus_def,
    show {η | IsVertexMetricAdmissible G V₁ V₂ η} = {η | IsVertexMetricAdmissible G V₂ V₁ η} from
      Set.ext fun _ ↦ ⟨IsVertexMetricAdmissible.symm, IsVertexMetricAdmissible.symm⟩]

/-- Monotonicity of `vertexModulus` in `V₁` and `V₂`. -/
theorem vertexModulus_mono {V : Type*} {G : SimpleGraph V} {V₁ V₁' V₂ V₂' : Set V}
    (h₁ : V₁ ⊆ V₁') (h₂ : V₂ ⊆ V₂') :
    vertexModulus G V₁ V₂ ≤ vertexModulus G V₁' V₂' := by
  rw [vertexModulus_eq_iInf, vertexModulus_eq_iInf]
  exact le_iInf₂ fun η hη ↦ vertexModulus_eq_iInf G V₁ V₂ ▸
    vertexModulus_le_of_admissible (hη.mono h₁ h₂)

/-- The **vertex extremal length** `(vertexModulus G V₁ V₂)⁻¹` in `ℝ≥0∞`. -/
noncomputable def vertexExtremalLength {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V) : ℝ≥0∞ :=
  (vertexModulus G V₁ V₂)⁻¹

theorem vertexExtremalLength_def {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V) :
    vertexExtremalLength G V₁ V₂ = (vertexModulus G V₁ V₂)⁻¹ := by rfl

/-- Symmetry of `vertexExtremalLength` in `V₁` and `V₂`. -/
theorem vertexExtremalLength_symm {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V) :
    vertexExtremalLength G V₁ V₂ = vertexExtremalLength G V₂ V₁ := by
  rw [vertexExtremalLength_def, vertexExtremalLength_def, vertexModulus_symm]

/-- Antitonicity of `vertexExtremalLength` in `V₁` and `V₂`. -/
theorem vertexExtremalLength_anti {V : Type*} {G : SimpleGraph V} {V₁ V₁' V₂ V₂' : Set V}
    (h₁ : V₁ ⊆ V₁') (h₂ : V₂ ⊆ V₂') :
    vertexExtremalLength G V₁' V₂' ≤ vertexExtremalLength G V₁ V₂ := by
  rw [vertexExtremalLength_def, vertexExtremalLength_def]
  exact ENNReal.inv_le_inv.mpr (vertexModulus_mono h₁ h₂)

/-- The **vertex modulus to infinity** from `V₀ : Finset V`, defined as the infimum of
`vertexModulus G V₀ Wᶜ` over all finite supersets `W ⊇ V₀`. -/
noncomputable def vertexModulusToInf {V : Type*} (G : SimpleGraph V) (V₀ : Finset V) : ℝ≥0∞ :=
  ⨅ (W : Finset V) (_ : (V₀ : Set V) ⊆ (W : Set V)), vertexModulus G (V₀ : Set V) (W : Set V)ᶜ

theorem vertexModulusToInf_def {V : Type*} (G : SimpleGraph V) (V₀ : Finset V) :
    vertexModulusToInf G V₀ =
      ⨅ (W : Finset V) (_ : (V₀ : Set V) ⊆ (W : Set V)),
        vertexModulus G (V₀ : Set V) (W : Set V)ᶜ := by rfl

/-- The **vertex extremal length to infinity** `(vertexModulusToInf G V₀)⁻¹` in `ℝ≥0∞`. -/
noncomputable def vertexExtremalLengthToInf {V : Type*} (G : SimpleGraph V) (V₀ : Finset V) :
    ℝ≥0∞ :=
  (vertexModulusToInf G V₀)⁻¹

theorem vertexExtremalLengthToInf_def {V : Type*} (G : SimpleGraph V) (V₀ : Finset V) :
    vertexExtremalLengthToInf G V₀ = (vertexModulusToInf G V₀)⁻¹ := by rfl

/-- Supremum characterization of `vertexExtremalLengthToInf`. -/
theorem vertexExtremalLengthToInf_eq_iSup {V : Type*} (G : SimpleGraph V) (V₀ : Finset V) :
    vertexExtremalLengthToInf G V₀ =
      ⨆ (W : Finset V) (_ : (V₀ : Set V) ⊆ (W : Set V)),
        vertexExtremalLength G (V₀ : Set V) (W : Set V)ᶜ := by
  simp only [vertexExtremalLengthToInf_def, vertexModulusToInf_def, vertexExtremalLength_def,
    ENNReal.inv_iInf]

/-- A simple graph `G : SimpleGraph V` is **VEL-parabolic** if every nonempty finite subset
`V₀ : Finset V` has infinite vertex extremal length to infinity
(`vertexExtremalLengthToInf G V₀ = ⊤`). -/
def IsVELParabolic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (V₀ : Finset V), V₀.Nonempty → vertexExtremalLengthToInf G V₀ = ⊤

theorem isVELParabolic_def {V : Type*} (G : SimpleGraph V) :
    IsVELParabolic G ↔ ∀ V₀ : Finset V, V₀.Nonempty → vertexExtremalLengthToInf G V₀ = ⊤ := by rfl

theorem isVELParabolic_iff {V : Type*} {G : SimpleGraph V} :
    IsVELParabolic G ↔ ∀ V₀ : Finset V, V₀.Nonempty → vertexExtremalLengthToInf G V₀ = ⊤ := by rfl

/-- Equivalence of `IsVELParabolic G` with vanishing `vertexModulusToInf` on all nonempty finite
subsets. -/
theorem isVELParabolic_iff_vertexModulusToInf_eq_zero {V : Type*} {G : SimpleGraph V} :
    IsVELParabolic G ↔ ∀ V₀ : Finset V, V₀.Nonempty → vertexModulusToInf G V₀ = 0 := by
  simp only [isVELParabolic_iff, vertexExtremalLengthToInf_def, ENNReal.inv_eq_top]

end VertexExtremalLengthDefs

/-! ### Bounded-conductance comparison with edge resistance and VEL-parabolic implications -/

section EdgeComparison

private lemma add_sq_le_two_mul_sq_add_sq (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  cases a using ENNReal.recTopCoe with
  | top => simp [sq]
  | coe a =>
    cases b using ENNReal.recTopCoe with
    | top => simp [sq]
    | coe b =>
      norm_cast
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private lemma walk_support_le_darts_pair {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ¬ p.Nil) (η : V → ℝ≥0∞) :
    (p.support.map η).sum ≤ (p.darts.map (fun d ↦ η d.fst + η d.snd)).sum := by
  induction p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
  | @cons a b c h q ih =>
    cases q with
    | nil => simp
    | @cons b' d e h' q' =>
      have ih' := ih (fun hnil ↦ by cases hnil)
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.darts_cons, List.map_cons,
        List.sum_cons] at ih' ⊢
      calc η a + (η b + (q'.support.map η).sum)
          ≤ η a + ((η b + η d) + (q'.darts.map (fun x ↦ η x.fst + η x.snd)).sum) :=
            add_le_add_right ih' (η a)
        _ ≤ (η a + η b) + ((η b + η d) + (q'.darts.map (fun x ↦ η x.fst + η x.snd)).sum) := by
            rw [add_assoc (η a) (η b)]
            exact add_le_add_right le_add_self (η a)

/-- **Bounded-conductance comparison between vertex extremal length and edge resistance** (He 1999,
Lemma 5.4). If `c` is a locally finite conductance network with `infVertexConductance c v ≤ C`
for all `v : V` (`0 < C`), then for any disjoint subsets `V₁, V₂ ⊆ V`,
`vertexExtremalLength G V₁ V₂ ≤ ENNReal.ofReal (2 * C) * edgeResistance G c V₁ V₂`. -/
theorem vertexExtremalLength_le_mul_edgeResistance {V : Type*} {G : SimpleGraph V}
    {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c) {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ v : V, infVertexConductance c v ≤ C) {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂) :
    vertexExtremalLength G V₁ V₂ ≤ ENNReal.ofReal (2 * C) * edgeResistance G c V₁ V₂ := by
  have h2C_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * C) := ENNReal.ofReal_pos.mpr (by positivity)
  have h2C_top : ENNReal.ofReal (2 * C) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmod_inv : (ENNReal.ofReal (2 * C))⁻¹ * edgeConductance G c V₁ V₂ ≤
      vertexModulus G V₁ V₂ := by
    rw [vertexModulus_eq_iInf]
    refine le_iInf₂ fun η hη ↦ ?_
    let m : V → V → ℝ≥0∞ := fun x y ↦ η x + η y
    have hm_adm : IsEdgeMetricAdmissible G V₁ V₂ m := by
      rw [isEdgeMetricAdmissible_iff]
      refine ⟨fun x y ↦ add_comm _ _, fun u hu v hv p ↦ ?_⟩
      have huv : u ≠ v := fun heq ↦ Set.disjoint_left.mp hdisj hu (heq ▸ hv)
      have hnnil : ¬ p.Nil := fun hnil ↦ by cases hnil; exact huv rfl
      exact (hη u hu v hv p).trans (walk_support_le_darts_pair p hnnil η)
    have hE_le : edgeMetricEnergy c m ≤ ENNReal.ofReal (2 * C) * vertexMetricEnergy η := by
      rw [edgeMetricEnergy_def, vertexMetricEnergy_def]
      have hsum_le : ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (m x y) ^ 2 ≤
          2 * ((∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (η x) ^ 2) +
            ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (η y) ^ 2) := by
        calc ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (m x y) ^ 2
            ≤ ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (2 * ((η x) ^ 2 + (η y) ^ 2)) :=
              tsum_le_tsum fun x ↦ tsum_le_tsum fun y ↦
                mul_le_mul_right (add_sq_le_two_mul_sq_add_sq (η x) (η y)) _
          _ = 2 * ∑' x : V, ∑' y : V,
                ((c x y : ℝ≥0∞) * (η x) ^ 2 + (c x y : ℝ≥0∞) * (η y) ^ 2) := by
              simp_rw [show ∀ x y : V, (c x y : ℝ≥0∞) * (2 * ((η x) ^ 2 + (η y) ^ 2)) =
                2 * ((c x y : ℝ≥0∞) * (η x) ^ 2 + (c x y : ℝ≥0∞) * (η y) ^ 2) from
                fun _ _ ↦ by ring, ENNReal.tsum_mul_left]
          _ = 2 * ((∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (η x) ^ 2) +
                ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (η y) ^ 2) := by simp_rw [tsum_add]
      have hrow : ∀ x : V, (∑' y : V, (c x y : ℝ≥0∞)) ≤ ENNReal.ofReal C := fun x ↦ by
        classical
        have hfin := hc.finite_support x
        rw [tsum_eq_sum (s := hfin.toFinset) fun y hy ↦ by
          have hc0 : c x y = 0 := by
            by_contra hne
            exact hy (hfin.mem_toFinset.mpr (by simpa [Function.mem_support] using hne))
          simp [hc0]]
        have heq : ∑ y ∈ hfin.toFinset, (c x y : ℝ≥0∞) =
            ENNReal.ofReal (infVertexConductance c x) := by
          rw [infVertexConductance_eq_sum c x hfin.coe_toFinset.ge,
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ NNReal.coe_nonneg _]
          exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_coe_nnreal.symm
        rw [heq]; exact ENNReal.ofReal_le_ofReal (hC x)
      have hpart1 : ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (η x) ^ 2 ≤
          ENNReal.ofReal C * ∑' x : V, (η x) ^ 2 := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun x ↦ ?_
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (hrow x) _
      have hpart2 : ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (η y) ^ 2 ≤
          ENNReal.ofReal C * ∑' x : V, (η x) ^ 2 := by
        rw [tsum_comm]
        simp_rw [show ∀ y x : V, c x y = c y x from fun y x ↦ hc.symm x y]
        exact hpart1
      calc (2 : ℝ≥0∞)⁻¹ * ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (m x y) ^ 2
          ≤ (2 : ℝ≥0∞)⁻¹ * (2 * ((∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (η x) ^ 2) +
              ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (η y) ^ 2)) :=
            mul_le_mul_right hsum_le _
        _ = (∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (η x) ^ 2) +
              ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (η y) ^ 2 := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        _ ≤ ENNReal.ofReal C * (∑' x : V, (η x) ^ 2) +
              ENNReal.ofReal C * (∑' x : V, (η x) ^ 2) := add_le_add hpart1 hpart2
        _ = ENNReal.ofReal (2 * C) * ∑' x : V, (η x) ^ 2 := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]; ring
    calc (ENNReal.ofReal (2 * C))⁻¹ * edgeConductance G c V₁ V₂
        ≤ (ENNReal.ofReal (2 * C))⁻¹ * (ENNReal.ofReal (2 * C) * vertexMetricEnergy η) :=
          mul_le_mul_right ((edgeConductance_le_of_admissible c hm_adm).trans hE_le) _
      _ = vertexMetricEnergy η := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h2C_pos.ne' h2C_top, one_mul]
  have hmod : edgeConductance G c V₁ V₂ ≤ ENNReal.ofReal (2 * C) * vertexModulus G V₁ V₂ := by
    calc edgeConductance G c V₁ V₂
        = ENNReal.ofReal (2 * C) *
            ((ENNReal.ofReal (2 * C))⁻¹ * edgeConductance G c V₁ V₂) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h2C_pos.ne' h2C_top, one_mul]
      _ ≤ ENNReal.ofReal (2 * C) * vertexModulus G V₁ V₂ := mul_le_mul_right hmod_inv _
  rw [vertexExtremalLength_def, edgeResistance_def]
  have hinv : (ENNReal.ofReal (2 * C))⁻¹ * (vertexModulus G V₁ V₂)⁻¹ ≤
      (edgeConductance G c V₁ V₂)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl h2C_pos.ne') (Or.inl h2C_top)]
    exact ENNReal.inv_le_inv.mpr hmod
  calc (vertexModulus G V₁ V₂)⁻¹
      = ENNReal.ofReal (2 * C) * ((ENNReal.ofReal (2 * C))⁻¹ * (vertexModulus G V₁ V₂)⁻¹) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h2C_pos.ne' h2C_top, one_mul]
    _ ≤ ENNReal.ofReal (2 * C) * (edgeConductance G c V₁ V₂)⁻¹ := mul_le_mul_right hinv _

/-- **VEL-parabolicity implies extremal recurrence** under uniformly bounded vertex conductances. -/
theorem isExtremalRecurrent_of_isVELParabolic {V : Type*} {G : SimpleGraph V} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ v : V, infVertexConductance c v ≤ C) (hvel : IsVELParabolic G) :
    IsExtremalRecurrent G c := by
  rw [isExtremalRecurrent_iff]
  intro V₀ hV₀
  have htop : vertexExtremalLengthToInf G V₀ = ⊤ := (isVELParabolic_iff.mp hvel) V₀ hV₀
  have hle : vertexExtremalLengthToInf G V₀ ≤
      ENNReal.ofReal (2 * C) * edgeResistanceToInf G c V₀ := by
    rw [vertexExtremalLengthToInf_eq_iSup, edgeResistanceToInf_eq_iSup]
    refine iSup₂_le fun W hW ↦ ?_
    have hdisj : Disjoint (V₀ : Set V) (W : Set V)ᶜ :=
      Set.disjoint_left.mpr fun _ hx hxc ↦ hxc (hW hx)
    exact (vertexExtremalLength_le_mul_edgeResistance hc hCpos hC hdisj).trans
      (mul_le_mul_right (le_iSup₂ (f := fun (W : Finset V) (_ : (V₀ : Set V) ⊆ (W : Set V)) ↦
        edgeResistance G c (V₀ : Set V) (W : Set V)ᶜ) W hW) _)
  rw [htop, top_le_iff] at hle
  rcases ENNReal.mul_eq_top.mp hle with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact absurd h1 ENNReal.ofReal_ne_top

/-- **VEL-parabolicity implies the discrete Liouville property** on connected locally finite
networks with uniformly bounded vertex conductances. -/
theorem hasLiouvilleProperty_of_isVELParabolic {V : Type*} {G : SimpleGraph V} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (hconn : (conductanceSupportGraph c).Connected)
    (hle : conductanceSupportGraph c ≤ G) {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ v : V, infVertexConductance c v ≤ C) (hvel : IsVELParabolic G) :
    HasLiouvilleProperty c :=
  hasLiouvilleProperty_of_isExtremalRecurrent hc hconn hle
    (isExtremalRecurrent_of_isVELParabolic hc hCpos hC hvel)

end EdgeComparison

/-! ### Single-finset propagation and superadditivity across separating layers -/

section SeparatingLayers

private lemma vertexModulusToInf_singleton_step {V : Type*} {G : SimpleGraph V} {x y : V}
    (hadj : G.Adj x y) (hx : vertexModulusToInf G {x} = 0) :
    vertexModulusToInf G {y} = 0 := by
  classical
  refine eq_zero_of_forall_pos_le fun ε hε ↦ ?_
  let δ : ℝ≥0∞ := min (4 : ℝ≥0∞)⁻¹ (ε * (4 : ℝ≥0∞)⁻¹)
  have hlt : vertexModulusToInf G {x} < δ :=
    hx ▸ lt_min (by norm_num) (ENNReal.mul_pos hε.ne' (by norm_num))
  rw [vertexModulusToInf_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨W, _, hltW⟩ := hlt
  rw [vertexModulus_eq_iInf] at hltW; simp only [iInf_lt_iff] at hltW
  obtain ⟨η, hη, hηE⟩ := hltW
  have hηx_le : η x ≤ (2 : ℝ≥0∞)⁻¹ := by
    by_contra! hgt
    have h4 : (4 : ℝ≥0∞)⁻¹ ≤ (η x) ^ 2 := by
      calc (4 : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞)⁻¹) ^ 2 := by
            rw [sq, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
        _ ≤ (η x) ^ 2 := pow_le_pow_left hgt.le 2
    exact not_lt_of_ge (h4.trans (single_le_vertexMetricEnergy η x))
      (hηE.trans_le (min_le_left _ _))
  let W' : Finset V := insert y W
  have hη'_adm : IsVertexMetricAdmissible G (({y} : Finset V) : Set V) (W' : Set V)ᶜ
      (fun v ↦ 2 * η v) := by
    intro u hu v hv q
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu; subst hu
    have hW_sub : (W' : Set V)ᶜ ⊆ (W : Set V)ᶜ :=
      Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.subset_insert u W))
    have hp := hη x (by simp) v (hW_sub hv) (SimpleGraph.Walk.cons hadj q)
    simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons] at hp
    have hhalf_le : (2 : ℝ≥0∞)⁻¹ ≤ (q.support.map η).sum := by
      have hsub := tsub_le_iff_left.mpr (hp.trans (add_le_add_left hηx_le _))
      rwa [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by norm_num)] at hsub
    rw [list_sum_map_smul, ← ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num)]
    exact mul_le_mul_right hhalf_le 2
  calc vertexModulusToInf G {y}
      ≤ vertexModulus G (({y} : Finset V) : Set V) (W' : Set V)ᶜ := iInf₂_le W' (by simp [W'])
    _ ≤ vertexMetricEnergy (fun v ↦ 2 * η v) := vertexModulus_le_of_admissible hη'_adm
    _ = 4 * vertexMetricEnergy η := by rw [vertexMetricEnergy_smul]; norm_num
    _ ≤ 4 * (ε * (4 : ℝ≥0∞)⁻¹) := mul_le_mul_right (hηE.le.trans (min_le_right _ _)) 4
    _ = ε := by
        rw [mul_comm ε, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma vertexModulusToInf_union_eq_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hA : vertexModulusToInf G A = 0) (hB : vertexModulusToInf G B = 0) :
    vertexModulusToInf G (A ∪ B) = 0 := by
  refine eq_zero_of_forall_pos_le fun ε hε ↦ ?_
  let δ : ℝ≥0∞ := ε * (2 : ℝ≥0∞)⁻¹
  have hltA : vertexModulusToInf G A < δ := hA ▸ ENNReal.mul_pos hε.ne' (by norm_num)
  have hltB : vertexModulusToInf G B < δ := hB ▸ ENNReal.mul_pos hε.ne' (by norm_num)
  rw [vertexModulusToInf_def] at hltA hltB; simp only [iInf_lt_iff] at hltA hltB
  obtain ⟨W₁, hW₁, hη₁_lt⟩ := hltA; obtain ⟨W₂, hW₂, hη₂_lt⟩ := hltB
  rw [vertexModulus_eq_iInf] at hη₁_lt hη₂_lt; simp only [iInf_lt_iff] at hη₁_lt hη₂_lt
  obtain ⟨η₁, hη₁, hE₁⟩ := hη₁_lt; obtain ⟨η₂, hη₂, hE₂⟩ := hη₂_lt
  let W : Finset V := W₁ ∪ W₂
  have hABW : ((A ∪ B : Finset V) : Set V) ⊆ (W : Set V) := by
    rw [Finset.coe_union, Finset.coe_union]; exact Set.union_subset_union hW₁ hW₂
  have hη_adm : IsVertexMetricAdmissible G ((A ∪ B : Finset V) : Set V) (W : Set V)ᶜ
      (fun v ↦ max (η₁ v) (η₂ v)) := by
    intro u hu v hv p
    rw [Finset.coe_union] at hu
    rcases hu with huA | huB
    · exact (hη₁ u huA v
        (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_left) hv) p).trans
        (list_sum_map_mono (fun _ ↦ le_max_left _ _) _)
    · exact (hη₂ u huB v
        (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_right) hv) p).trans
        (list_sum_map_mono (fun _ ↦ le_max_right _ _) _)
  calc vertexModulusToInf G (A ∪ B)
      ≤ vertexModulus G ((A ∪ B : Finset V) : Set V) (W : Set V)ᶜ := iInf₂_le W hABW
    _ ≤ vertexMetricEnergy (fun v ↦ max (η₁ v) (η₂ v)) := vertexModulus_le_of_admissible hη_adm
    _ ≤ vertexMetricEnergy η₁ + vertexMetricEnergy η₂ := vertexMetricEnergy_max_le η₁ η₂
    _ ≤ δ + δ := add_le_add hE₁.le hE₂.le
    _ = ε := by dsimp only [δ]; rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- **Single-finset propagation for VEL-parabolicity.** On a connected simple graph `G`, if a
single nonempty finite set `V₀ : Finset V` satisfies `vertexExtremalLengthToInf G V₀ = ⊤`, then
`IsVELParabolic G`. -/
theorem isVELParabolic_of_exists_finset {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {V₀ : Finset V} (hV₀ : V₀.Nonempty) (htop : vertexExtremalLengthToInf G V₀ = ⊤) :
    IsVELParabolic G := by
  classical
  rw [isVELParabolic_iff_vertexModulusToInf_eq_zero]
  have hzero : vertexModulusToInf G V₀ = 0 := by
    rwa [vertexExtremalLengthToInf_def, ENNReal.inv_eq_top] at htop
  obtain ⟨x₀, hx₀⟩ := hV₀
  have hx₀_zero : vertexModulusToInf G {x₀} = 0 := le_antisymm (by
    rw [← hzero, vertexModulusToInf_def, vertexModulusToInf_def]
    exact le_iInf₂ fun W hW ↦ iInf₂_le_of_le W
      (Finset.coe_singleton x₀ ▸ Set.singleton_subset_iff.mpr (hW hx₀))
      (vertexModulus_mono (Finset.coe_singleton x₀ ▸ Set.singleton_subset_iff.mpr hx₀)
        subset_rfl)) bot_le
  have hwalk_zero : ∀ {a b : V}, G.Walk a b →
      vertexModulusToInf G {a} = 0 → vertexModulusToInf G {b} = 0 := by
    intro a b p; induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (vertexModulusToInf_singleton_step hadj ha)
  have hall_single : ∀ y : V, vertexModulusToInf G {y} = 0 := fun y ↦
    let ⟨p⟩ := hconn x₀ y; hwalk_zero p hx₀_zero
  intro S hS
  induction S using Finset.cons_induction with
  | empty => exact absurd rfl hS.ne_empty
  | cons a T _ ih =>
    rw [Finset.cons_eq_insert]
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simpa using hall_single a
    · rw [← Finset.singleton_union]
      exact vertexModulusToInf_union_eq_zero (hall_single a) (ih hTne)

private lemma walk_support_append_sublist_left {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : p.support.Sublist (p.append q).support := by
  rw [SimpleGraph.Walk.support_append]
  exact List.sublist_append_left p.support q.support.tail

private lemma walk_support_append_sublist_right {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : q.support.Sublist (p.append q).support := by
  rw [SimpleGraph.Walk.support_append]
  have htail : q.support = v :: q.support.tail := by cases q <;> rfl
  have hdrop : p.support = p.support.dropLast ++ [v] := by
    have h := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil p)).symm
    rwa [SimpleGraph.Walk.getLast_support p] at h
  rw [hdrop, List.append_assoc, List.singleton_append, ← htail]
  exact List.sublist_append_right _ _

/-- Extracts a prefix walk up to the first hit of `B`, with `dropLast` disjoint from `B`. -/
private lemma walk_exists_first_hit_prefix {V : Type*} {G : SimpleGraph V} {B : Set V}
    {u v : V} (p : G.Walk u v) (hv : v ∈ B) :
    ∃ (b : V) (q : G.Walk u b), b ∈ B ∧ q.support.Sublist p.support ∧
      ∀ y ∈ q.support.dropLast, y ∉ B := by
  induction p with
  | @nil a => exact ⟨a, SimpleGraph.Walk.nil, hv, List.Sublist.refl _, by simp⟩
  | @cons a b c h q ih =>
    by_cases ha : a ∈ B
    · exact ⟨a, SimpleGraph.Walk.nil, ha, by simp, by simp⟩
    · obtain ⟨b₀, r, hb₀, hsub, hdrop⟩ := ih hv
      refine ⟨b₀, SimpleGraph.Walk.cons h r, hb₀, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.support_cons]; exact List.Sublist.cons_cons a hsub
      · intro y hy
        have hr_ne : r.support ≠ [] := SimpleGraph.Walk.support_ne_nil r
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hr_ne, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact ha
        · exact hdrop y hy'

/-- Extracts a direct subwalk from `A` to `B` whose `tail` avoids `A` and `dropLast` avoids `B`. -/
private lemma walk_exists_direct_subwalk {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ A) (hv : v ∈ B) :
    ∃ (a b : V) (q : G.Walk a b), a ∈ A ∧ b ∈ B ∧ q.support.Sublist p.support ∧
      (∀ y ∈ q.support.dropLast, y ∉ B) ∧ (∀ y ∈ q.support.tail, y ∉ A) := by
  classical
  obtain ⟨b, p₁, hb, hsub₁, hdrop₁⟩ := walk_exists_first_hit_prefix p hv
  obtain ⟨a, p₂, ha, hsub₂, hdrop₂⟩ := walk_exists_first_hit_prefix p₁.reverse hu
  have hrev : p₂.reverse.support.Sublist p₁.support := by
    have h := hsub₂.reverse
    rw [SimpleGraph.Walk.support_reverse, List.reverse_reverse] at h
    rwa [SimpleGraph.Walk.support_reverse]
  refine ⟨a, b, p₂.reverse, ha, hb, hrev.trans hsub₁, ?_, ?_⟩
  · intro y hy
    have hmem : y ∈ p₂.reverse.support := (List.dropLast_sublist _).subset hy
    have hmem₁ : y ∈ p₁.support := hrev.subset hmem
    by_cases hyb : y = b
    · have hcount₁ : p₁.support.count b = 1 := by
        have hsplit := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil p₁)).symm
        rw [SimpleGraph.Walk.getLast_support p₁] at hsplit
        rw [hsplit, List.count_append, List.count_eq_zero.mpr (fun h ↦ hdrop₁ b h hb)]
        simp
      have hcount₂ : p₂.reverse.support.count b ≤ 1 := (hrev.count_le b).trans hcount₁.le
      have hsplit₂ := (List.dropLast_append_getLast
        (SimpleGraph.Walk.support_ne_nil p₂.reverse)).symm
      rw [SimpleGraph.Walk.getLast_support p₂.reverse] at hsplit₂
      rw [hsplit₂, List.count_append] at hcount₂
      have hge1 : 1 ≤ p₂.reverse.support.dropLast.count b := List.count_pos_iff.mpr (hyb ▸ hy)
      simp only [List.count_singleton_self] at hcount₂
      omega
    · have hsplit₁ := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil p₁)).symm
      rw [SimpleGraph.Walk.getLast_support p₁] at hsplit₁
      rw [hsplit₁, List.mem_append, List.mem_singleton] at hmem₁
      exact hdrop₁ y (hmem₁.resolve_right hyb)
  · intro y hy
    have htail : p₂.reverse.support.tail = p₂.support.dropLast.reverse := by
      rw [SimpleGraph.Walk.support_reverse]
      have hne : p₂.support ≠ [] := SimpleGraph.Walk.support_ne_nil p₂
      have hsplit := (List.dropLast_append_getLast hne).symm
      nth_rw 1 [hsplit]
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]
    rw [htail, List.mem_reverse] at hy
    exact hdrop₂ y hy

private lemma walk_exists_subwalk_between {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {u v : V} (p : G.Walk u v)
    (hA : ∃ a ∈ A, a ∈ p.support) (hB : ∃ b ∈ B, b ∈ p.support) :
    ∃ (a b : V) (q : G.Walk a b), a ∈ A ∧ b ∈ B ∧
      (q.support.Sublist p.support ∨ q.reverse.support.Sublist p.support) := by
  classical
  obtain ⟨a, haA, hap⟩ := hA
  let p₁ := p.takeUntil a hap
  let p₂ := p.dropUntil a hap
  have hp : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hap
  obtain ⟨b, hbB, hbp⟩ := hB
  rw [← hp, SimpleGraph.Walk.support_append, List.mem_append] at hbp
  rcases hbp with hb1 | hb2
  · let q₂ := p₁.dropUntil b hb1
    have hq : (p₁.takeUntil b hb1).append q₂ = p₁ := SimpleGraph.Walk.take_spec p₁ hb1
    refine ⟨a, b, q₂.reverse, haA, hbB, Or.inr ?_⟩
    rw [SimpleGraph.Walk.reverse_reverse]
    exact (hq ▸ walk_support_append_sublist_right (p₁.takeUntil b hb1) q₂).trans
      (hp ▸ walk_support_append_sublist_left p₁ p₂)
  · have hb2' : b ∈ p₂.support := (List.tail_sublist _).subset hb2
    let q₁ := p₂.takeUntil b hb2'
    have hq : q₁.append (p₂.dropUntil b hb2') = p₂ := SimpleGraph.Walk.take_spec p₂ hb2'
    refine ⟨a, b, q₁, haA, hbB, Or.inl ?_⟩
    exact (hq ▸ walk_support_append_sublist_left q₁ (p₂.dropUntil b hb2')).trans
      (hp ▸ walk_support_append_sublist_right p₁ p₂)

/-- The **direct annular region** between `A` and `B` in `G`, consisting of all vertices belonging
to a direct walk from `A` to `B` whose `dropLast` avoids `B` and whose `tail` avoids `A`. -/
private def directRegion {V : Type*} (G : SimpleGraph V) (A B : Set V) : Set V :=
  {x | ∃ (a b : V) (q : G.Walk a b), a ∈ A ∧ b ∈ B ∧ x ∈ q.support ∧
    (∀ y ∈ q.support.dropLast, y ∉ B) ∧ (∀ y ∈ q.support.tail, y ∉ A)}

private lemma disjoint_directRegion_of_separating {V : Type*} {G : SimpleGraph V}
    {A₁ B₁ A₂ B₂ : Set V} (hdisj_B₁A₂ : Disjoint B₁ A₂)
    (hsep₁ : ∀ a ∈ A₁, ∀ b ∈ B₂, ∀ p : G.Walk a b, ∃ z ∈ B₁, z ∈ p.support)
    (hsep₂ : ∀ a ∈ B₁, ∀ b ∈ B₂, ∀ p : G.Walk a b, ∃ z ∈ A₂, z ∈ p.support) :
    Disjoint (directRegion G A₁ B₁) (directRegion G A₂ B₂) := by
  classical
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases hx₁ with ⟨a₁, b₁, q₁, ha₁, hb₁, hxq₁, hdrop₁, -⟩
  rcases hx₂ with ⟨a₂, b₂, q₂, ha₂, hb₂, hxq₂, -, htail₂⟩
  have hq₂_no_B₁ : ∀ z ∈ q₂.support, z ∉ B₁ := fun z hzq₂ hzB₁ ↦ by
    have hza₂ : z ≠ a₂ := fun heq ↦ Set.disjoint_left.mp hdisj_B₁A₂ hzB₁ (heq ▸ ha₂)
    let r := q₂.dropUntil z hzq₂
    have hr_spec : (q₂.takeUntil z hzq₂).append r = q₂ := SimpleGraph.Walk.take_spec q₂ hzq₂
    obtain ⟨w, hwA₂, hwr⟩ := hsep₂ z hzB₁ b₂ hb₂ r
    have hw_in_q₂ : w ∈ q₂.support := (hr_spec ▸ walk_support_append_sublist_right _ r).subset hwr
    have hwa₂ : w ≠ a₂ := by
      intro heq
      have ha₂_r : a₂ ∈ r.support := heq ▸ hwr
      have hcount : q₂.support.count a₂ = 1 := by
        have hhd : q₂.support = a₂ :: q₂.support.tail := by cases q₂ <;> rfl
        rw [hhd, List.count_cons_self, List.count_eq_zero.mpr (fun h ↦ htail₂ a₂ h ha₂)]
      have htake_ne : (q₂.takeUntil z hzq₂).support.dropLast ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        rw [List.length_dropLast, List.length_nil] at hlen
        have hpos : 0 < (q₂.takeUntil z hzq₂).support.length :=
          List.length_pos_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)
        have h1 : (q₂.takeUntil z hzq₂).support.length = 1 := by omega
        have : (q₂.takeUntil z hzq₂).length = 0 := by
          rw [SimpleGraph.Walk.length_support] at h1; omega
        exact hza₂ (SimpleGraph.Walk.eq_of_length_eq_zero this).symm
      have ha₂_drop : a₂ ∈ (q₂.takeUntil z hzq₂).support.dropLast := by
        have hhd : (q₂.takeUntil z hzq₂).support = a₂ :: (q₂.takeUntil z hzq₂).support.tail := by
          cases q₂.takeUntil z hzq₂ <;> rfl
        have htail_ne : (q₂.takeUntil z hzq₂).support.tail ≠ [] := by
          intro ht; rw [hhd, ht] at htake_ne; simp at htake_ne
        rw [hhd, List.dropLast_cons_of_ne_nil htail_ne]
        exact List.mem_cons_self
      have hsplit_q₂ : q₂.support = (q₂.takeUntil z hzq₂).support.dropLast ++ r.support := by
        have h1 : q₂.support = ((q₂.takeUntil z hzq₂).append r).support :=
          congrArg SimpleGraph.Walk.support hr_spec.symm
        have hdrop_t : (q₂.takeUntil z hzq₂).support =
            (q₂.takeUntil z hzq₂).support.dropLast ++ [z] := by
          have h := (List.dropLast_append_getLast
            (SimpleGraph.Walk.support_ne_nil (q₂.takeUntil z hzq₂))).symm
          rwa [SimpleGraph.Walk.getLast_support] at h
        have htail_r : r.support = z :: r.support.tail := by cases r <;> rfl
        rw [h1, SimpleGraph.Walk.support_append, hdrop_t, List.append_assoc,
          List.singleton_append, ← htail_r, List.dropLast_concat]
      rw [hsplit_q₂, List.count_append] at hcount
      have hc1 : 1 ≤ (q₂.takeUntil z hzq₂).support.dropLast.count a₂ :=
        List.count_pos_iff.mpr ha₂_drop
      have hc2 : 1 ≤ r.support.count a₂ := List.count_pos_iff.mpr ha₂_r
      omega
    have hhd : q₂.support = a₂ :: q₂.support.tail := by cases q₂ <;> rfl
    rw [hhd, List.mem_cons] at hw_in_q₂
    exact htail₂ w (hw_in_q₂.resolve_left hwa₂) hwA₂
  have hxb₁ : x ≠ b₁ := fun heq ↦ hq₂_no_B₁ x hxq₂ (heq ▸ hb₁)
  let p_left := q₁.takeUntil x hxq₁
  let p_right := q₂.dropUntil x hxq₂
  obtain ⟨z, hzB₁, hzp⟩ := hsep₁ a₁ ha₁ b₂ hb₂ (p_left.append p_right)
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hzp
  rcases hzp with hzl | hzr
  · have hz_in_q₁ : z ∈ q₁.support :=
      (SimpleGraph.Walk.take_spec q₁ hxq₁ ▸ walk_support_append_sublist_left p_left _).subset hzl
    have hzb₁ : z ≠ b₁ := by
      intro heq
      have hb₁_left : b₁ ∈ p_left.support := heq ▸ hzl
      have hcount : q₁.support.count b₁ = 1 := by
        have hsplit := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil q₁)).symm
        rw [SimpleGraph.Walk.getLast_support q₁] at hsplit
        rw [hsplit, List.count_append, List.count_eq_zero.mpr (fun h ↦ hdrop₁ b₁ h hb₁)]
        simp
      have hb₁_tail : b₁ ∈ (q₁.dropUntil x hxq₁).support.tail := by
        have hhd : (q₁.dropUntil x hxq₁).support = x :: (q₁.dropUntil x hxq₁).support.tail := by
          cases q₁.dropUntil x hxq₁ <;> rfl
        have hb₁_mem : b₁ ∈ (q₁.dropUntil x hxq₁).support := SimpleGraph.Walk.end_mem_support _
        rw [hhd, List.mem_cons] at hb₁_mem
        exact hb₁_mem.resolve_left hxb₁.symm
      have hsplit_q₁ : q₁.support = p_left.support ++ (q₁.dropUntil x hxq₁).support.tail := by
        have h1 : q₁.support = (p_left.append (q₁.dropUntil x hxq₁)).support :=
          congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec q₁ hxq₁).symm
        rw [h1, SimpleGraph.Walk.support_append]
      rw [hsplit_q₁, List.count_append] at hcount
      have hc1 : 1 ≤ p_left.support.count b₁ := List.count_pos_iff.mpr hb₁_left
      have hc2 : 1 ≤ (q₁.dropUntil x hxq₁).support.tail.count b₁ := List.count_pos_iff.mpr hb₁_tail
      omega
    have hsplit := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil q₁)).symm
    rw [SimpleGraph.Walk.getLast_support q₁] at hsplit
    rw [hsplit, List.mem_append, List.mem_singleton] at hz_in_q₁
    exact hdrop₁ z (hz_in_q₁.resolve_right hzb₁) hzB₁
  · have hz_in_q₂ : z ∈ q₂.support :=
      (SimpleGraph.Walk.take_spec q₂ hxq₂ ▸ walk_support_append_sublist_right _ p_right).subset
        ((List.tail_sublist _).subset hzr)
    exact hq₂_no_B₁ z hz_in_q₂ hzB₁

private lemma isVertexMetricAdmissible_indicator_directRegion {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {η : V → ℝ≥0∞} (hη : IsVertexMetricAdmissible G A B η) :
    IsVertexMetricAdmissible G A B (Set.indicator (directRegion G A B) η) := by
  intro u hu v hv p
  obtain ⟨a, b, q, ha, hb, hsub, hdrop, htail⟩ := walk_exists_direct_subwalk p hu hv
  have hmem : ∀ y ∈ q.support, y ∈ directRegion G A B := fun y hy ↦
    ⟨a, b, q, ha, hb, hy, hdrop, htail⟩
  have hmap : q.support.map (Set.indicator (directRegion G A B) η) = q.support.map η :=
    List.map_congr_left fun y hy ↦ Set.indicator_of_mem (hmem y hy) η
  calc (1 : ℝ≥0∞) ≤ (q.support.map η).sum := hη a ha b hb q
    _ = (q.support.map (Set.indicator (directRegion G A B) η)).sum := congrArg List.sum hmap.symm
    _ ≤ (p.support.map (Set.indicator (directRegion G A B) η)).sum :=
        walk_support_sum_le_of_sublist hsub _

private lemma vertexMetricEnergy_indicator_le {V : Type*} (R : Set V) (η : V → ℝ≥0∞) :
    vertexMetricEnergy (Set.indicator R η) ≤ vertexMetricEnergy η := by
  rw [vertexMetricEnergy_def, vertexMetricEnergy_def]
  refine tsum_le_tsum fun v ↦ ?_
  by_cases hv : v ∈ R
  · simp [hv]
  · simp [hv]

/-- **Superadditivity of vertex extremal length across separating layers** (He 1999, Lemma 5.1).
For `m ≥ 1` and `2m` mutually disjoint vertex sets `S 0, S 1, ..., S (2m - 1)` such that whenever
`i₁ < i₂ < i₃`, every `G`-walk from `S i₁` to `S i₃` intersects `S i₂`,
`∑ k : Fin m, vertexExtremalLength G (S ⟨2 * k, _⟩) (S ⟨2 * k + 1, _⟩) ≤
  vertexExtremalLength G (S ⟨0, _⟩) (S ⟨2 * m - 1, _⟩)`. -/
theorem sum_vertexExtremalLength_le_of_separating {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (hm : 0 < m) (S : Fin (2 * m) → Set V)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hsep : ∀ (i₁ i₂ i₃ : Fin (2 * m)), i₁ < i₂ → i₂ < i₃ →
      ∀ u ∈ S i₁, ∀ v ∈ S i₃, ∀ p : G.Walk u v, ∃ w ∈ S i₂, w ∈ p.support) :
    ∑ k : Fin m,
        vertexExtremalLength G (S ⟨2 * k.val, by omega⟩) (S ⟨2 * k.val + 1, by omega⟩) ≤
      vertexExtremalLength G (S ⟨0, by omega⟩) (S ⟨2 * m - 1, by omega⟩) := by
  classical
  let A : Fin m → Set V := fun k ↦ S ⟨2 * k.val, by omega⟩
  let B : Fin m → Set V := fun k ↦ S ⟨2 * k.val + 1, by omega⟩
  let R : Fin m → Set V := fun k ↦ directRegion G (A k) (B k)
  let L : Fin m → ℝ≥0∞ := fun k ↦ vertexExtremalLength G (A k) (B k)
  let M : Fin m → ℝ≥0∞ := fun k ↦ vertexModulus G (A k) (B k)
  let S₀ : Set V := S ⟨0, by omega⟩
  let S₁ : Set V := S ⟨2 * m - 1, by omega⟩
  have hR_disj : Pairwise fun k l ↦ Disjoint (R k) (R l) := by
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · exact disjoint_directRegion_of_separating
        (hdisj (show (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * l.val, by omega⟩ by
          intro h; have := congrArg Fin.val h; dsimp at this; omega))
        (hsep ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ ⟨2 * l.val + 1, by omega⟩
          (by simp) (by simp only [Fin.mk_lt_mk]; omega))
        (hsep ⟨2 * k.val + 1, by omega⟩ ⟨2 * l.val, by omega⟩ ⟨2 * l.val + 1, by omega⟩
          (by simp only [Fin.mk_lt_mk]; omega) (by simp))
    · exact (disjoint_directRegion_of_separating
        (hdisj (show (⟨2 * l.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * k.val, by omega⟩ by
          intro h; have := congrArg Fin.val h; dsimp at this; omega))
        (hsep ⟨2 * l.val, by omega⟩ ⟨2 * l.val + 1, by omega⟩ ⟨2 * k.val + 1, by omega⟩
          (by simp) (by simp only [Fin.mk_lt_mk]; omega))
        (hsep ⟨2 * l.val + 1, by omega⟩ ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
          (by simp only [Fin.mk_lt_mk]; omega) (by simp))).symm
  have hwalk_cross : ∀ (k : Fin m) {u v : V}, u ∈ S₀ → v ∈ S₁ → ∀ p : G.Walk u v,
      ∀ η : V → ℝ≥0∞, IsVertexMetricAdmissible G (A k) (B k) η → 1 ≤ (p.support.map η).sum := by
    intro k u v hu hv p η hη
    have hA : ∃ a ∈ A k, a ∈ p.support := by
      by_cases hk0 : k.val = 0
      · exact ⟨u, by simpa [A, S₀, hk0] using hu, SimpleGraph.Walk.start_mem_support p⟩
      · exact hsep ⟨0, by omega⟩ ⟨2 * k.val, by omega⟩ ⟨2 * m - 1, by omega⟩
          (by simp only [Fin.mk_lt_mk]; omega) (by simp only [Fin.mk_lt_mk]; omega) u hu v hv p
    have hB : ∃ b ∈ B k, b ∈ p.support := by
      by_cases hkm : 2 * k.val + 1 = 2 * m - 1
      · exact ⟨v, by simpa [B, S₁, hkm] using hv, SimpleGraph.Walk.end_mem_support p⟩
      · exact hsep ⟨0, by omega⟩ ⟨2 * k.val + 1, by omega⟩ ⟨2 * m - 1, by omega⟩
          (by simp only [Fin.mk_lt_mk]; omega) (by simp only [Fin.mk_lt_mk]; omega) u hu v hv p
    obtain ⟨a, b, q, ha, hb, hsub | hsub⟩ := walk_exists_subwalk_between p hA hB
    · exact (hη a ha b hb q).trans (walk_support_sum_le_of_sublist hsub η)
    · have hrev := hη a ha b hb q
      rw [← List.sum_reverse, ← List.map_reverse, ← SimpleGraph.Walk.support_reverse] at hrev
      exact hrev.trans (walk_support_sum_le_of_sublist hsub η)
  change ∑ k : Fin m, L k ≤ vertexExtremalLength G S₀ S₁
  by_cases hex_top : ∃ k : Fin m, L k = ⊤
  · obtain ⟨k₀, hk₀⟩ := hex_top
    have hM0 : M k₀ = 0 := by rwa [show L k₀ = (M k₀)⁻¹ from rfl, ENNReal.inv_eq_top] at hk₀
    have hMtot : vertexModulus G S₀ S₁ = 0 := le_antisymm (by
      rw [← hM0]; change vertexModulus G S₀ S₁ ≤ vertexModulus G (A k₀) (B k₀)
      rw [vertexModulus_eq_iInf G (A k₀) (B k₀)]
      refine le_iInf₂ fun η hη ↦ vertexModulus_le_of_admissible ?_
      exact fun u hu v hv p ↦ hwalk_cross k₀ hu hv p η hη) bot_le
    rw [vertexExtremalLength_def, hMtot, ENNReal.inv_zero]
    exact le_top
  push Not at hex_top
  set S_L : ℝ≥0∞ := ∑ k : Fin m, L k
  by_cases hSL0 : S_L = 0
  · rw [hSL0]; exact bot_le
  have hSL_top : S_L ≠ ⊤ := ENNReal.sum_ne_top.mpr fun k _ ↦ hex_top k
  have hSL_pos : 0 < S_L := pos_iff_ne_zero.mpr hSL0
  rw [vertexExtremalLength_def, ← ENNReal.inv_le_inv, inv_inv]
  have hbound : ∀ r : ℝ≥0∞, 1 < r → r ≠ ⊤ → vertexModulus G S₀ S₁ ≤ r * S_L⁻¹ := by
    intro r hr1 hrtop
    have hchoose : ∀ k : Fin m, ∃ η : V → ℝ≥0∞,
        (∀ v, v ∉ R k → η v = 0) ∧
        (L k ≠ 0 → IsVertexMetricAdmissible G (A k) (B k) η ∧
          vertexMetricEnergy η ≤ r * M k) := by
      intro k
      by_cases hLk0 : L k = 0
      · exact ⟨0, fun _ _ ↦ rfl, fun h ↦ absurd hLk0 h⟩
      · have hMk_top : M k ≠ ⊤ := by
          intro htop; exact hLk0 (by simp [L, vertexExtremalLength_def, M, htop])
        have hMk_pos : 0 < M k := pos_iff_ne_zero.mpr fun h0 ↦
          hex_top k (by simp [L, vertexExtremalLength_def, M, h0])
        have hlt : vertexModulus G (A k) (B k) < r * M k := by
          change M k < r * M k
          calc M k = 1 * M k := (one_mul _).symm
            _ < r * M k := ENNReal.mul_lt_mul_left hMk_pos.ne' hMk_top hr1
        rw [vertexModulus_eq_iInf] at hlt; simp only [iInf_lt_iff] at hlt
        obtain ⟨η, hη, hηE⟩ := hlt
        exact ⟨Set.indicator (R k) η, fun v hv ↦ Set.indicator_of_notMem hv η,
          fun _ ↦ ⟨isVertexMetricAdmissible_indicator_directRegion hη,
            (vertexMetricEnergy_indicator_le (R k) η).trans hηE.le⟩⟩
    choose η hη_supp hη_prop using hchoose
    let w : Fin m → ℝ≥0∞ := fun k ↦ L k * S_L⁻¹
    let η_tot : V → ℝ≥0∞ := fun v ↦ ∑ k : Fin m, w k * η k v
    have hw_sum : ∑ k : Fin m, w k = 1 := by
      simp only [w, ← Finset.sum_mul]
      exact ENNReal.mul_inv_cancel hSL0 hSL_top
    have hηtot_adm : IsVertexMetricAdmissible G S₀ S₁ η_tot := by
      intro u hu v hv p
      calc (1 : ℝ≥0∞) = ∑ k : Fin m, w k := hw_sum.symm
        _ ≤ ∑ k : Fin m, w k * (p.support.map (η k)).sum := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hLk0 : L k = 0
            · simp [w, hLk0]
            · calc w k = w k * 1 := (mul_one _).symm
                _ ≤ w k * (p.support.map (η k)).sum :=
                    mul_le_mul_right (hwalk_cross k hu hv p (η k) (hη_prop k hLk0).1) (w k)
        _ = ∑ k : Fin m, (p.support.map (fun x ↦ w k * η k x)).sum :=
            Finset.sum_congr rfl fun k _ ↦ (list_sum_map_smul (w k) (η k) p.support).symm
        _ = (p.support.map η_tot).sum := (list_sum_map_finset_sum Finset.univ _ p.support).symm
    have hsq_disj : ∀ v : V, (η_tot v) ^ 2 = ∑ k : Fin m, (w k) ^ 2 * (η k v) ^ 2 := fun v ↦ by
      by_cases hex : ∃ k : Fin m, v ∈ R k
      · obtain ⟨k₀, hk₀⟩ := hex
        have hzero : ∀ k ∈ (Finset.univ : Finset (Fin m)), k ≠ k₀ → w k * η k v = 0 :=
          fun k _ hne ↦ by
            have hnot : v ∉ R k := Set.disjoint_right.mp (hR_disj hne) hk₀
            simp [hη_supp k v hnot]
        have hzero_sq : ∀ k ∈ (Finset.univ : Finset (Fin m)), k ≠ k₀ →
            (w k) ^ 2 * (η k v) ^ 2 = 0 := fun k hk hne ↦ by
          have := hzero k hk hne; rw [← mul_pow, this, zero_pow two_ne_zero]
        dsimp only [η_tot]
        rw [Finset.sum_eq_single k₀ hzero (fun h ↦ absurd (Finset.mem_univ k₀) h),
          Finset.sum_eq_single k₀ hzero_sq (fun h ↦ absurd (Finset.mem_univ k₀) h), mul_pow]
      · push Not at hex
        have h1 : η_tot v = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [hη_supp k v (hex k)]
        have h2 : ∑ k : Fin m, (w k) ^ 2 * (η k v) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [hη_supp k v (hex k)]
        rw [h1, zero_pow two_ne_zero, h2]
    have hE_tot : vertexMetricEnergy η_tot ≤ r * S_L⁻¹ := by
      rw [vertexMetricEnergy_def]
      simp_rw [hsq_disj]
      rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      have hterm : ∀ k : Fin m, (∑' v : V, (w k) ^ 2 * (η k v) ^ 2) ≤
          r * (L k * (S_L⁻¹) ^ 2) := fun k ↦ by
        rw [ENNReal.tsum_mul_left]
        change (w k) ^ 2 * vertexMetricEnergy (η k) ≤ r * (L k * (S_L⁻¹) ^ 2)
        by_cases hLk0 : L k = 0
        · simp [w, hLk0]
        · have hLk_top : L k ≠ ⊤ := hex_top k
          have hMk_eq : M k = (L k)⁻¹ := by simp [L, M, vertexExtremalLength_def]
          calc (w k) ^ 2 * vertexMetricEnergy (η k)
              ≤ (w k) ^ 2 * (r * M k) := mul_le_mul_right (hη_prop k hLk0).2 _
            _ = r * ((L k * (L k)⁻¹) * (L k * (S_L⁻¹) ^ 2)) := by
                dsimp only [w]; rw [hMk_eq, mul_pow, sq (L k)]; ring
            _ = r * (L k * (S_L⁻¹) ^ 2) := by
                rw [ENNReal.mul_inv_cancel hLk0 hLk_top, one_mul]
      calc ∑ k : Fin m, ∑' v : V, (w k) ^ 2 * (η k v) ^ 2
          ≤ ∑ k : Fin m, r * (L k * (S_L⁻¹) ^ 2) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = r * ((∑ k : Fin m, L k) * (S_L⁻¹) ^ 2) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = r * ((S_L * S_L⁻¹) * S_L⁻¹) := by change r * (S_L * (S_L⁻¹) ^ 2) = _; ring
        _ = r * S_L⁻¹ := by rw [ENNReal.mul_inv_cancel hSL0 hSL_top, one_mul]
    exact (vertexModulus_le_of_admissible hηtot_adm).trans hE_tot
  by_contra! hlt
  have hSLinv_pos : 0 < S_L⁻¹ := ENNReal.inv_pos.mpr hSL_top
  have hSLinv_top : S_L⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hSL0
  rcases eq_or_ne (vertexModulus G S₀ S₁) ⊤ with htop | hmod_top
  · exact absurd (htop ▸ hbound 2 (by norm_num) (by norm_num))
      (not_le_of_gt (ENNReal.mul_lt_top (by norm_num) hSLinv_top.lt_top))
  · let r : ℝ≥0∞ := (1 + vertexModulus G S₀ S₁ / S_L⁻¹) / 2
    have hquot : 1 < vertexModulus G S₀ S₁ / S_L⁻¹ := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hSLinv_pos.ne') (Or.inl hSLinv_top), one_mul]
      exact hlt
    have hquot_top : vertexModulus G S₀ S₁ / S_L⁻¹ ≠ ⊤ :=
      ENNReal.div_ne_top hmod_top hSLinv_pos.ne'
    have hr1 : 1 < r := by
      dsimp only [r]
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
      have : (2 : ℝ≥0∞) = 1 + 1 := by norm_num
      rw [this]
      exact ENNReal.add_lt_add_left ENNReal.one_ne_top hquot
    have hrtop : r ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hquot_top⟩) (by norm_num)
    have hr_lt : r < vertexModulus G S₀ S₁ / S_L⁻¹ := by
      dsimp only [r]
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      rw [mul_two]
      exact ENNReal.add_lt_add_right hquot_top hquot
    have hmul_lt : r * S_L⁻¹ < vertexModulus G S₀ S₁ := by
      have h1 := ENNReal.mul_lt_mul_left hSLinv_pos.ne' hSLinv_top hr_lt
      rwa [ENNReal.div_mul_cancel hSLinv_pos.ne' hSLinv_top] at h1
    exact not_le_of_gt hmul_lt (hbound r hr1 hrtop)

/-- **Infinite separating-sequence criterion for VEL-parabolicity.** On a connected simple graph
`G`, if `(V_k)_{k ∈ ℕ}` is a sequence of pairwise disjoint vertex subsets with `V_0 = (V₀ : Set V)`
for a nonempty `V₀ : Finset V`, every `V_{i₂}` separating `V_{i₁}` from `V_{i₃}` for `i₁ < i₂ < i₃`,
and every layer `V_n` separating `V_0` from the complement of some finite superset `W ⊇ V₀`, with
`∑' k : ℕ, vertexExtremalLength G (V_seq (2 * k)) (V_seq (2 * k + 1)) = ⊤`, then
`IsVELParabolic G`. -/
theorem isVELParabolic_of_separating_seq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (V_seq : ℕ → Set V) {V₀ : Finset V} (hV₀_ne : V₀.Nonempty) (hV₀ : V_seq 0 = (V₀ : Set V))
    (hdisj : Pairwise fun i j ↦ Disjoint (V_seq i) (V_seq j))
    (hsep : ∀ i₁ i₂ i₃ : ℕ, i₁ < i₂ → i₂ < i₃ →
      ∀ u ∈ V_seq i₁, ∀ v ∈ V_seq i₃, ∀ p : G.Walk u v, ∃ w ∈ V_seq i₂, w ∈ p.support)
    (hsep_inf : ∀ n : ℕ, ∃ W : Finset V, (V₀ : Set V) ⊆ (W : Set V) ∧
      ∀ u ∈ V_seq 0, ∀ v ∈ (W : Set V)ᶜ, ∀ p : G.Walk u v, ∃ w ∈ V_seq n, w ∈ p.support)
    (hdiv : ∑' k : ℕ, vertexExtremalLength G (V_seq (2 * k)) (V_seq (2 * k + 1)) = ⊤) :
    IsVELParabolic G := by
  refine isVELParabolic_of_exists_finset hconn hV₀_ne ?_
  rw [vertexExtremalLengthToInf_eq_iSup, eq_top_iff, ← hdiv, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let M : ℕ := s.sup id + 1
  have hMpos : 0 < M := Nat.succ_pos _
  obtain ⟨W, hVW, hWsep⟩ := hsep_inf (2 * M - 1)
  have hsum_le_fin : ∑ k ∈ s, vertexExtremalLength G (V_seq (2 * k)) (V_seq (2 * k + 1)) ≤
      ∑ k : Fin M, vertexExtremalLength G (V_seq (2 * k.val)) (V_seq (2 * k.val + 1)) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ vertexExtremalLength G (V_seq (2 * k)) (V_seq (2 * k + 1))) M]
    refine Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_range.mpr ?_
    have := Finset.le_sup (f := id) hk; simp only [id_eq] at this; omega
  have hfin_le : ∑ k : Fin M, vertexExtremalLength G (V_seq (2 * k.val)) (V_seq (2 * k.val + 1)) ≤
      vertexExtremalLength G (V_seq 0) (V_seq (2 * M - 1)) :=
    sum_vertexExtremalLength_le_of_separating hMpos (fun i : Fin (2 * M) ↦ V_seq i.val)
      (fun i j hij ↦ hdisj (Fin.val_ne_of_ne hij))
      (fun i₁ i₂ i₃ h12 h23 ↦ hsep i₁.val i₂.val i₃.val h12 h23)
  have hlayer_le_W : vertexExtremalLength G (V_seq 0) (V_seq (2 * M - 1)) ≤
      vertexExtremalLength G (V₀ : Set V) (W : Set V)ᶜ := by
    rw [vertexExtremalLength_def, vertexExtremalLength_def, ENNReal.inv_le_inv, hV₀]
    rw [vertexModulus_def, vertexModulus_eq_iInf]
    refine le_iInf₂ fun η hη ↦ ?_
    rw [← vertexModulus_def]
    refine vertexModulus_le_of_admissible fun u hu v hv p ↦ ?_
    obtain ⟨w, hw_mem, hw_sup⟩ := hWsep u (hV₀ ▸ hu) v hv p
    classical
    let p₁ := p.takeUntil w hw_sup
    have hp₁_sub : p₁.support.Sublist p.support :=
      SimpleGraph.Walk.take_spec p hw_sup ▸
        walk_support_append_sublist_left p₁ (p.dropUntil w hw_sup)
    exact (hη u hu w hw_mem p₁).trans (walk_support_sum_le_of_sublist hp₁_sub η)
  exact (hsum_le_fin.trans (hfin_le.trans hlayer_le_W)).trans
    (le_iSup₂ (f := fun (W : Finset V) (_ : (V₀ : Set V) ⊆ (W : Set V)) ↦
      vertexExtremalLength G (V₀ : Set V) (W : Set V)ᶜ) W hVW)

/-- **Uniform positive lower-bound separating-sequence criterion for VEL-parabolicity.** Under the
same separating-sequence hypotheses as `isVELParabolic_of_separating_seq`, if there is a uniform
constant `c > 0` such that `c ≤ vertexExtremalLength G (V_seq (2 * k)) (V_seq (2 * k + 1))` for
every `k : ℕ`, then `IsVELParabolic G`. -/
theorem isVELParabolic_of_separating_seq_pos {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (V_seq : ℕ → Set V) {V₀ : Finset V} (hV₀_ne : V₀.Nonempty) (hV₀ : V_seq 0 = (V₀ : Set V))
    (hdisj : Pairwise fun i j ↦ Disjoint (V_seq i) (V_seq j))
    (hsep : ∀ i₁ i₂ i₃ : ℕ, i₁ < i₂ → i₂ < i₃ →
      ∀ u ∈ V_seq i₁, ∀ v ∈ V_seq i₃, ∀ p : G.Walk u v, ∃ w ∈ V_seq i₂, w ∈ p.support)
    (hsep_inf : ∀ n : ℕ, ∃ W : Finset V, (V₀ : Set V) ⊆ (W : Set V) ∧
      ∀ u ∈ V_seq 0, ∀ v ∈ (W : Set V)ᶜ, ∀ p : G.Walk u v, ∃ w ∈ V_seq n, w ∈ p.support)
    {c : ℝ≥0∞} (hcpos : 0 < c)
    (hlb : ∀ k : ℕ, c ≤ vertexExtremalLength G (V_seq (2 * k)) (V_seq (2 * k + 1))) :
    IsVELParabolic G := by
  refine isVELParabolic_of_separating_seq hconn V_seq hV₀_ne hV₀ hdisj hsep hsep_inf ?_
  rw [eq_top_iff]
  have hconst_top : (∑' _ : ℕ, c) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hcpos.ne'
  rw [← hconst_top]
  exact tsum_le_tsum hlb

end SeparatingLayers

/-! ### `[Nontrivial]` witnesses on `Fin 3` and `ℕ` -/

section VertexExtremalLengthWitnesses

/-- **Exact evaluation witness on `Fin 3`.** On the 3-vertex path graph `0 — 1 — 2` on `Fin 3`,
the vertex extremal length between `{0}` and `{2}` equals `3`. -/
theorem vertexExtremalLength_fin_three_path :
    let G : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel fun x y : Fin 3 ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
    vertexExtremalLength G {0} {2} = 3 := by
  intro G
  have h01 : G.Adj 0 1 := by simp [G]
  have h12 : G.Adj 1 2 := by simp [G]
  let walk02 : G.Walk 0 2 := SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil)
  have hmod : vertexModulus G {0} {2} = (3 : ℝ≥0∞)⁻¹ := by
    refine le_antisymm ?_ ?_
    · have hη_adm : IsVertexMetricAdmissible G {0} {2} (fun _ ↦ (3 : ℝ≥0∞)⁻¹) := by
        rintro u rfl v rfl p
        have hlen : 3 ≤ p.support.length := by
          cases p with
          | @cons _ b _ h q =>
            have hb1 : b = 1 := by
              have h' := h; simp only [G, SimpleGraph.fromRel_adj] at h'
              fin_cases b <;> simp_all
            subst hb1
            cases q with
            | @cons _ c _ h' q' =>
              simp only [SimpleGraph.Walk.support_cons, List.length_cons]
              have hq' : 1 ≤ q'.support.length :=
                List.length_pos_of_ne_nil (SimpleGraph.Walk.support_ne_nil q')
              omega
        have hsum : (p.support.map (fun _ : Fin 3 ↦ (3 : ℝ≥0∞)⁻¹)).sum =
            (p.support.length : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
        rw [hsum]
        calc (1 : ℝ≥0∞) = (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ :=
              (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
          _ ≤ (p.support.length : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ :=
              mul_le_mul_left (Nat.cast_le.mpr hlen) _
      calc vertexModulus G {0} {2}
          ≤ vertexMetricEnergy (fun _ : Fin 3 ↦ (3 : ℝ≥0∞)⁻¹) :=
            vertexModulus_le_of_admissible hη_adm
        _ = (3 : ℝ≥0∞)⁻¹ := by
            rw [vertexMetricEnergy_def, tsum_fintype, Fin.sum_univ_three]
            have h3 : ((3 : ℝ≥0∞)⁻¹) ^ 2 + ((3 : ℝ≥0∞)⁻¹) ^ 2 + ((3 : ℝ≥0∞)⁻¹) ^ 2 =
                (3 : ℝ≥0∞) * ((3 : ℝ≥0∞)⁻¹) ^ 2 := by ring
            rw [h3, sq, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    · rw [vertexModulus_eq_iInf]
      refine le_iInf₂ fun η hη ↦ ?_
      have hge1 : (1 : ℝ≥0∞) ≤ η 0 + η 1 + η 2 := by
        have h := hη 0 rfl 2 rfl walk02
        simpa [walk02, add_assoc] using h
      rw [vertexMetricEnergy_def, tsum_fintype, Fin.sum_univ_three]
      have hcs : (η 0 + η 1 + η 2) ^ 2 ≤ 3 * (η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2) := by
        cases h0 : η 0 using ENNReal.recTopCoe with
        | top => simp [sq]
        | coe a =>
          cases h1 : η 1 using ENNReal.recTopCoe with
          | top => simp [sq]
          | coe b =>
            cases h2 : η 2 using ENNReal.recTopCoe with
            | top => simp [sq]
            | coe c =>
              norm_cast; rw [← NNReal.coe_le_coe]; push_cast
              nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((b : ℝ) - c), sq_nonneg ((c : ℝ) - a)]
      have h1le : (1 : ℝ≥0∞) ≤ 3 * (η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2) :=
        ((show (1 : ℝ≥0∞) = 1 ^ 2 by simp).trans_le (pow_le_pow_left hge1 2)).trans hcs
      calc (3 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (3 : ℝ≥0∞)⁻¹ * (3 * (η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2)) := mul_le_mul_right h1le _
        _ = η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2 := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [vertexExtremalLength_def, hmod, inv_inv]

/-- **Positive witness for `IsVELParabolic` on `ℕ`.** The infinite half-line path graph on `ℕ`
(joining `n` and `n + 1`) is VEL-parabolic, proved via `isVELParabolic_of_separating_seq_pos`. -/
theorem isVELParabolic_natPath :
    IsVELParabolic (SimpleGraph.fromRel fun x y : ℕ ↦ y = x + 1) := by
  let G : SimpleGraph ℕ := SimpleGraph.fromRel fun x y : ℕ ↦ y = x + 1
  change IsVELParabolic G
  have hstep : ∀ n : ℕ, G.Adj n (n + 1) := fun n ↦ by simp [G]
  have hconn : G.Connected := SimpleGraph.Connected.mk fun a b ↦ by
    have h0 : ∀ n : ℕ, G.Reachable 0 n := fun n ↦ by
      induction n with
      | zero => exact SimpleGraph.Reachable.refl 0
      | succ k ih => exact ih.trans (hstep k).reachable
    exact (h0 a).symm.trans (h0 b)
  have hadj_step : ∀ x y : ℕ, G.Adj x y → y = x + 1 ∨ x = y + 1 := fun x y h ↦ by
    simp only [G, SimpleGraph.fromRel_adj] at h; exact h.2
  have hwalk_iv : ∀ {u v : ℕ} (p : G.Walk u v) (k : ℕ), u ≤ k → k ≤ v → k ∈ p.support := by
    intro u v p
    induction p with
    | @nil a => intro k hu hv; have hka : k = a := by omega
                rw [hka]; simp
    | @cons a b c h q ih =>
      intro k ha hc
      by_cases hka : k = a
      · subst hka; simp
      · rcases hadj_step a b h with rfl | rfl
        · exact List.mem_cons_of_mem _ (ih k (by omega) hc)
        · exact List.mem_cons_of_mem _ (ih k (by omega) hc)
  refine isVELParabolic_of_separating_seq_pos hconn (fun n : ℕ ↦ ({n} : Set ℕ))
    (V₀ := {0}) (by simp) (by simp)
    (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
    (fun i₁ i₂ i₃ h12 h23 u hu v hv p ↦ by
      rw [Set.mem_singleton_iff] at hu hv; subst hu; subst hv
      exact ⟨i₂, rfl, hwalk_iv p i₂ h12.le h23.le⟩)
    (fun n ↦ ⟨Finset.range (n + 1), by simp, fun u hu v hv p ↦ by
      rw [Set.mem_singleton_iff] at hu; subst hu
      have hvn : n < v := by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hv; omega
      exact ⟨n, rfl, hwalk_iv p n (Nat.zero_le n) hvn.le⟩⟩)
    (c := 1) zero_lt_one fun k ↦ ?_
  rw [vertexExtremalLength_def, ENNReal.le_inv_iff_mul_le, one_mul]
  have hη_adm : IsVertexMetricAdmissible G {2 * k} {2 * k + 1}
      (fun x ↦ if x = 2 * k then 1 else 0) := by
    rintro u rfl v rfl p
    have hmem : (1 : ℝ≥0∞) ∈ p.support.map (fun x ↦ if x = 2 * k then (1 : ℝ≥0∞) else 0) :=
      List.mem_map.mpr ⟨2 * k, SimpleGraph.Walk.start_mem_support p, by simp⟩
    exact List.le_sum_of_mem hmem
  calc vertexModulus G {2 * k} {2 * k + 1}
      ≤ vertexMetricEnergy (fun x ↦ if x = 2 * k then 1 else 0) :=
        vertexModulus_le_of_admissible hη_adm
    _ = 1 := by
        rw [vertexMetricEnergy_def, tsum_eq_single (2 * k) fun x hx ↦ by simp [hx]]
        simp

/-- **Negative witness for `IsVELParabolic` on `ℕ`.** The complete graph `⊤ : SimpleGraph ℕ` is
not VEL-parabolic, since every admissible vertex metric from `{0}` to `Wᶜ` has energy at least
`1 / 2`. -/
theorem not_isVELParabolic_natComplete : ¬ IsVELParabolic (⊤ : SimpleGraph ℕ) := by
  intro hvel
  have hzero : vertexModulusToInf (⊤ : SimpleGraph ℕ) {0} = 0 :=
    (isVELParabolic_iff_vertexModulusToInf_eq_zero.mp hvel) {0} (by simp)
  have hlt : vertexModulusToInf (⊤ : SimpleGraph ℕ) {0} < (2 : ℝ≥0∞)⁻¹ := hzero ▸ (by norm_num)
  rw [vertexModulusToInf_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨W, h0W, hltW⟩ := hlt
  rw [vertexModulus_eq_iInf] at hltW; simp only [iInf_lt_iff] at hltW
  obtain ⟨η, hη, hηE⟩ := hltW
  let N : ℕ := W.sup id + 1
  have hNW : ∀ k : ℕ, N + k ∉ W := fun k hmem ↦ by
    have := Finset.le_sup (f := id) hmem; simp only [id_eq, N] at this; omega
  have hη0_lt : η 0 < 1 := by
    by_contra! hge
    have h1 : (1 : ℝ≥0∞) ≤ vertexMetricEnergy η :=
      ((show (1 : ℝ≥0∞) = 1 ^ 2 by simp).trans_le (pow_le_pow_left hge 2)).trans
        (single_le_vertexMetricEnergy η 0)
    exact not_lt_of_ge h1 (hηE.trans (by norm_num))
  have hstep_lb : ∀ k : ℕ, 1 - η 0 ≤ η (N + k) := fun k ↦ by
    have hne : (0 : ℕ) ≠ N + k := by omega
    have hadj : (⊤ : SimpleGraph ℕ).Adj 0 (N + k) := hne
    have hwalk := hη 0 (by simp) (N + k) (hNW k) hadj.toWalk
    simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hwalk
    exact tsub_le_iff_left.mpr hwalk
  have hdiff_pos : 0 < 1 - η 0 := tsub_pos_of_lt hη0_lt
  have hE_top : vertexMetricEnergy η = ⊤ := by
    rw [eq_top_iff, vertexMetricEnergy_def]
    have hinf : (∑' k : ℕ, (1 - η 0) ^ 2) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero 2 hdiff_pos.ne')
    calc (⊤ : ℝ≥0∞) = ∑' k : ℕ, (1 - η 0) ^ 2 := hinf.symm
      _ ≤ ∑' k : ℕ, (η (N + k)) ^ 2 := tsum_le_tsum fun k ↦ pow_le_pow_left (hstep_lb k) 2
      _ ≤ ∑' v : ℕ, (η v) ^ 2 :=
          tsum_comp_le_tsum_of_injective (fun a b h ↦ by omega) fun v ↦ (η v) ^ 2
  rw [hE_top] at hηE
  exact not_lt_of_ge le_top hηE

end VertexExtremalLengthWitnesses

end ProbabilityTheory

end
