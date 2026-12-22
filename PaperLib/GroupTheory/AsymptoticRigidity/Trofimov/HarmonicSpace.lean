module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.DiscretePoincare
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Space of Lipschitz Harmonic Functions, Caccioppoli, and Simultaneous Diagonalization

Under standard Lean axioms, definition of the space `SimpleGraph.LipschitzHarmonic G` of Lipschitz
harmonic functions
on a connected locally finite vertex-transitive graph `G`, its $H$-invariant Lipschitz seminorm,
the discrete Caccioppoli inequality, and simultaneous congruence diagonalization of two real
symmetric positive-definite matrices.

## Main declarations

* `SimpleGraph.IsHarmonic`, `SimpleGraph.IsLipschitzFunc`, `SimpleGraph.LipschitzHarmonic`,
  `SimpleGraph.constHarmonicSubmodule`, `SimpleGraph.lipSeminorm`.
* `SimpleGraph.caccioppoli_harmonic`: discrete Caccioppoli energy bound on `B(x₀, 2R)`
  controlled by `B(x₀, 4R)`.
* `SimpleGraph.exists_simultaneous_diag_posDef`: simultaneous congruence diagonalization of two
  real symmetric positive-definite matrices.
-/

@[expose] public section

open Set Finset BigOperators Matrix

namespace SimpleGraph

/-! ### 1. Lipschitz Harmonic Functions and the $H$-Invariant Seminorm -/

section HarmonicDefs

variable {V : Type*} {G : SimpleGraph V}

/-- A function `f : V → ℝ` is **harmonic** on a locally finite graph `G` if
`deg(x) * f(x) = ∑_{y ~ x} f(y)` for every vertex `x`. -/
def IsHarmonic (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) : Prop :=
  ∀ x : V, (G.degree x : ℝ) * f x = ∑ y ∈ G.neighborFinset x, f y

/-- A function `f : V → ℝ` is **Lipschitz** on `G` if its differences across edges are uniformly
bounded. -/
def IsLipschitzFunc (G : SimpleGraph V) (f : V → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : V, G.Adj x y → |f x - f y| ≤ L

theorem degree_eq_of_isPretransitive [G.LocallyFinite] {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (x y : V) : G.degree x = G.degree y := by
  obtain ⟨h, rfl⟩ := hpre.exists_smul_eq x y
  exact (h.val.degree_eq x).symm

theorem isHarmonic_const [G.LocallyFinite] (c : ℝ) : IsHarmonic G (fun _ ↦ c) := by
  intro x
  rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]

theorem isHarmonic_add [G.LocallyFinite] {f g : V → ℝ} (hf : IsHarmonic G f)
    (hg : IsHarmonic G g) : IsHarmonic G (f + g) := by
  intro x
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf x, hg x]

theorem isHarmonic_smul [G.LocallyFinite] (c : ℝ) {f : V → ℝ} (hf : IsHarmonic G f) :
    IsHarmonic G (c • f) := by
  intro x
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hf x]
  ring

theorem isHarmonic_comp_iso [G.LocallyFinite] (φ : G ≃g G) {f : V → ℝ} (hf : IsHarmonic G f) :
    IsHarmonic G (fun x ↦ f (φ x)) := by
  intro x
  rw [← φ.degree_eq x, hf (φ x)]
  refine Finset.sum_bij (fun y _ ↦ φ.symm y) ?_ ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset] at hy ⊢
    simpa using φ.symm.map_rel_iff.mpr hy
  · intro y₁ _ y₂ _ heq; exact φ.symm.injective heq
  · intro y hy
    rw [mem_neighborFinset] at hy
    refine ⟨φ y, (mem_neighborFinset G (φ x) (φ y)).mpr (φ.map_rel_iff.mpr hy), by simp⟩
  · intro y _; simp

theorem isLipschitzFunc_const (c : ℝ) : IsLipschitzFunc G (fun _ ↦ c) :=
  ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩

theorem isLipschitzFunc_add {f g : V → ℝ} (hf : IsLipschitzFunc G f) (hg : IsLipschitzFunc G g) :
    IsLipschitzFunc G (f + g) := by
  rcases hf with ⟨L₁, hL₁, hf⟩
  rcases hg with ⟨L₂, hL₂, hg⟩
  refine ⟨L₁ + L₂, add_nonneg hL₁ hL₂, fun x y hadj ↦ ?_⟩
  have h : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by simp; ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (hf x y hadj) (hg x y hadj))

theorem isLipschitzFunc_smul (c : ℝ) {f : V → ℝ} (hf : IsLipschitzFunc G f) :
    IsLipschitzFunc G (c • f) := by
  rcases hf with ⟨L, hL, hf⟩
  refine ⟨|c| * L, mul_nonneg (abs_nonneg c) hL, fun x y hadj ↦ ?_⟩
  have h : (c • f) x - (c • f) y = c * (f x - f y) := by simp [smul_eq_mul]; ring
  rw [h, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf x y hadj) (abs_nonneg c)

theorem isLipschitzFunc_comp_iso (φ : G ≃g G) {f : V → ℝ} (hf : IsLipschitzFunc G f) :
    IsLipschitzFunc G (fun x ↦ f (φ x)) := by
  rcases hf with ⟨L, hL, hf⟩
  exact ⟨L, hL, fun x y hadj ↦ hf (φ x) (φ y) (φ.map_rel_iff.mpr hadj)⟩

/-- On a connected graph, an edge-Lipschitz function with constant `L` satisfies
`|f x - f y| ≤ L * G.dist x y`. -/
theorem abs_sub_le_mul_dist (hconn : G.Connected) {f : V → ℝ} {L : ℝ}
    (hf : ∀ x y : V, G.Adj x y → |f x - f y| ≤ L) (x y : V) :
    |f x - f y| ≤ L * (G.dist x y : ℝ) := by
  obtain ⟨p, hp⟩ := exists_isGeodesicList hconn x y
  have hlen : p.length = G.dist x y + 1 := hp.1
  have hsub : ∀ k (hk : k < p.length),
      |f (p[0]'(by omega)) - f (p[k]'hk)| ≤ L * (k : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : f (p[0]'(by omega)) - f (p[k + 1]'hk) =
          (f (p[0]'(by omega)) - f (p[k]'(by omega))) +
            (f (p[k]'(by omega)) - f (p[k + 1]'hk)) := by ring
      rw [h1, Nat.cast_succ, mul_add, mul_one]
      exact (abs_add_le _ _).trans (add_le_add (ih (by omega)) (hf _ _ (hp.2.2.2 k hk)))
  have hx0 : p[0]'(by omega) = x := by
    have hh := hp.2.1
    cases p with
    | nil => simp at hh
    | cons a l => simpa using hh
  have hym : p[G.dist x y]'(by omega) = y := by
    have hl := hp.2.2.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
    have hidx : p.length - 1 = G.dist x y := by omega
    simpa [hidx] using Option.some.inj hl
  have hres := hsub (G.dist x y) (by omega)
  rwa [hx0, hym] at hres

/-- The real vector space of Lipschitz harmonic functions on a locally finite graph `G`. -/
def LipschitzHarmonic (G : SimpleGraph V) [G.LocallyFinite] : Submodule ℝ (V → ℝ) where
  carrier := {f | IsHarmonic G f ∧ IsLipschitzFunc G f}
  add_mem' := fun ha hb ↦ ⟨isHarmonic_add ha.1 hb.1, isLipschitzFunc_add ha.2 hb.2⟩
  zero_mem' := ⟨isHarmonic_const 0, isLipschitzFunc_const 0⟩
  smul_mem' := fun c _ ha ↦ ⟨isHarmonic_smul c ha.1, isLipschitzFunc_smul c ha.2⟩

@[simp]
theorem mem_lipschitzHarmonic [G.LocallyFinite] {f : V → ℝ} :
    f ∈ LipschitzHarmonic G ↔ IsHarmonic G f ∧ IsLipschitzFunc G f := Iff.rfl

/-- The 1-dimensional (when `Nonempty V`) submodule of constant functions inside
`LipschitzHarmonic G`. -/
def constHarmonicSubmodule (G : SimpleGraph V) [G.LocallyFinite] :
    Submodule ℝ (LipschitzHarmonic G) where
  carrier := {f | ∃ c : ℝ, ∀ x : V, f.val x = c}
  add_mem' := by
    rintro f g ⟨cf, hcf⟩ ⟨cg, hcg⟩
    exact ⟨cf + cg, fun x ↦ by simp [hcf x, hcg x]⟩
  zero_mem' := ⟨0, fun _ ↦ rfl⟩
  smul_mem' := by
    rintro a f ⟨c, hc⟩
    exact ⟨a * c, fun x ↦ by simp [hc x]⟩

@[simp]
theorem mem_constHarmonicSubmodule [G.LocallyFinite] {f : LipschitzHarmonic G} :
    f ∈ constHarmonicSubmodule G ↔ ∃ c : ℝ, ∀ x : V, f.val x = c := Iff.rfl

/-- The Lipschitz seminorm `sup_{x ~ y} |f x - f y|` on `V → ℝ`. -/
noncomputable def lipSeminorm (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : V, G.Adj x y ∧ r = |f x - f y|}

private lemma bddAbove_edgeDiffSet {f : V → ℝ} (hf : IsLipschitzFunc G f) :
    BddAbove {r : ℝ | ∃ x y : V, G.Adj x y ∧ r = |f x - f y|} := by
  rcases hf with ⟨L, _, hL⟩
  exact ⟨L, by rintro r ⟨x, y, hadj, rfl⟩; exact hL x y hadj⟩

theorem lipSeminorm_nonneg {f : V → ℝ} (hf : IsLipschitzFunc G f) : 0 ≤ lipSeminorm G f := by
  unfold lipSeminorm
  by_cases hne : {r : ℝ | ∃ x y : V, G.Adj x y ∧ r = |f x - f y|}.Nonempty
  · rcases hne with ⟨r, x, y, hadj, rfl⟩
    exact le_trans (abs_nonneg _) (le_csSup (bddAbove_edgeDiffSet hf) ⟨x, y, hadj, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem abs_sub_le_lipSeminorm {f : V → ℝ} (hf : IsLipschitzFunc G f) {x y : V}
    (hadj : G.Adj x y) : |f x - f y| ≤ lipSeminorm G f :=
  le_csSup (bddAbove_edgeDiffSet hf) ⟨x, y, hadj, rfl⟩

theorem lipSeminorm_le_iff {f : V → ℝ} (hf : IsLipschitzFunc G f) {L : ℝ} (hL : 0 ≤ L) :
    lipSeminorm G f ≤ L ↔ ∀ x y : V, G.Adj x y → |f x - f y| ≤ L := by
  constructor
  · intro h x y hadj; exact (abs_sub_le_lipSeminorm hf hadj).trans h
  · intro h
    unfold lipSeminorm
    by_cases hne : {r : ℝ | ∃ x y : V, G.Adj x y ∧ r = |f x - f y|}.Nonempty
    · exact csSup_le hne fun r ⟨x, y, hadj, hr⟩ ↦ hr ▸ h x y hadj
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hL

theorem lipSeminorm_add_le {f g : V → ℝ} (hf : IsLipschitzFunc G f) (hg : IsLipschitzFunc G g) :
    lipSeminorm G (f + g) ≤ lipSeminorm G f + lipSeminorm G g := by
  rw [lipSeminorm_le_iff (isLipschitzFunc_add hf hg)
    (add_nonneg (lipSeminorm_nonneg hf) (lipSeminorm_nonneg hg))]
  intro x y hadj
  have h : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by simp; ring
  rw [h]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_sub_le_lipSeminorm hf hadj) (abs_sub_le_lipSeminorm hg hadj))

theorem lipSeminorm_smul (c : ℝ) {f : V → ℝ} (hf : IsLipschitzFunc G f) :
    lipSeminorm G (c • f) = |c| * lipSeminorm G f := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, abs_zero, zero_mul]
    exact le_antisymm ((lipSeminorm_le_iff (isLipschitzFunc_const 0) le_rfl).mpr
      fun _ _ _ ↦ by simp) (lipSeminorm_nonneg (isLipschitzFunc_const 0))
  · apply le_antisymm
    · rw [lipSeminorm_le_iff (isLipschitzFunc_smul c hf)
        (mul_nonneg (abs_nonneg c) (lipSeminorm_nonneg hf))]
      intro x y hadj
      have h : (c • f) x - (c • f) y = c * (f x - f y) := by simp [smul_eq_mul]; ring
      rw [h, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_lipSeminorm hf hadj) (abs_nonneg c)
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, lipSeminorm_le_iff hf
        (div_nonneg (lipSeminorm_nonneg (isLipschitzFunc_smul c hf)) hpos.le)]
      intro x y hadj
      rw [le_div_iff₀' hpos, ← abs_mul]
      have h : c * (f x - f y) = (c • f) x - (c • f) y := by simp [smul_eq_mul]; ring
      rw [h]
      exact abs_sub_le_lipSeminorm (isLipschitzFunc_smul c hf) hadj

theorem lipSeminorm_comp_iso (φ : G ≃g G) (f : V → ℝ) :
    lipSeminorm G (fun x ↦ f (φ x)) = lipSeminorm G f := by
  unfold lipSeminorm
  congr 1
  ext r
  constructor
  · rintro ⟨x, y, hadj, rfl⟩
    exact ⟨φ x, φ y, φ.map_rel_iff.mpr hadj, rfl⟩
  · rintro ⟨x, y, hadj, rfl⟩
    exact ⟨φ.symm x, φ.symm y, φ.symm.map_rel_iff.mpr hadj, by simp⟩

theorem lipSeminorm_eq_zero_iff_const (hconn : G.Connected) [Nonempty V] {f : V → ℝ}
    (hf : IsLipschitzFunc G f) : lipSeminorm G f = 0 ↔ ∃ c : ℝ, ∀ x : V, f x = c := by
  constructor
  · intro h0
    obtain ⟨x₀⟩ := ‹Nonempty V›
    refine ⟨f x₀, fun x ↦ ?_⟩
    have hbound := abs_sub_le_mul_dist hconn (L := 0) (fun u v hadj ↦ by
      rw [← h0]; exact abs_sub_le_lipSeminorm hf hadj) x x₀
    simp only [zero_mul] at hbound
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)
  · rintro ⟨c, hc⟩
    exact le_antisymm ((lipSeminorm_le_iff hf le_rfl).mpr fun x y _ ↦ by
      simp [hc x, hc y]) (lipSeminorm_nonneg hf)

end HarmonicDefs

/-! ### 2. Discrete Caccioppoli Inequality -/

section Caccioppoli

variable {V : Type*} {G : SimpleGraph V}

private lemma caccioppoli_algebra (a b u v : ℝ) :
    (a ^ 2 + b ^ 2) * (u - v) ^ 2 ≤
      4 * (a ^ 2 * u - b ^ 2 * v) * (u - v) + 4 * (a - b) ^ 2 * (u ^ 2 + v ^ 2) := by
  nlinarith [sq_nonneg ((a + b) * (u - v) + 2 * (a - b) * (u + v)),
    sq_nonneg ((a - b) * (u - v))]

/-- **Discrete Caccioppoli inequality**: for any harmonic function `f` on a connected locally finite
graph `G` with bounded degree `Δ` and any radius `R ≥ 1`,
`∑_{u, v ∈ B(x₀, 2R), u ~ v} (f u - f v)^2 ≤ (Δ / R^2) * ∑_{x ∈ B(x₀, 4R)} (f x)^2`. -/
theorem caccioppoli_harmonic [G.LocallyFinite] {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) [DecidableRel G.Adj] (x₀ : V) {R : ℕ} (hR : 1 ≤ R)
    {f : V → ℝ} (hf : IsHarmonic G f) :
    ∑ u ∈ ballFinset hΔ (2 * R) x₀,
      ∑ v ∈ (ballFinset hΔ (2 * R) x₀).filter (G.Adj u), (f u - f v) ^ 2 ≤
      (Δ : ℝ) / (R : ℝ) ^ 2 * ∑ x ∈ ballFinset hΔ (4 * R) x₀, f x ^ 2 := by
  classical
  let B2 := ballFinset hΔ (2 * R) x₀
  let B4 := ballFinset hΔ (4 * R) x₀
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let φ : V → ℝ := fun x ↦
    min 1 (max 0 (((4 * R : ℝ) - (G.dist x₀ x : ℝ)) / (2 * R : ℝ)))
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x ↦ le_min zero_le_one (le_max_left _ _)
  have hφ_le_one : ∀ x, φ x ≤ 1 := fun x ↦ min_le_left _ _
  have hφ_one : ∀ x ∈ B2, φ x = 1 := by
    intro x hx
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn x₀ x).coe_dist_eq_edist] at hx
    have hdx : G.dist x₀ x ≤ 2 * R := by exact_mod_cast hx
    have hdxR : (G.dist x₀ x : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hdx
    have hge1 : 1 ≤ ((4 * R : ℝ) - (G.dist x₀ x : ℝ)) / (2 * R : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    dsimp only [φ]
    rw [max_eq_right (le_trans zero_le_one hge1), min_eq_left hge1]
  have hφ_zero : ∀ x, 4 * R ≤ G.dist x₀ x → φ x = 0 := by
    intro x hx
    have hdxR : 4 * (R : ℝ) ≤ (G.dist x₀ x : ℝ) := by exact_mod_cast hx
    have hle0 : ((4 * R : ℝ) - (G.dist x₀ x : ℝ)) / (2 * R : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    dsimp only [φ]
    rw [max_eq_left hle0, min_eq_right zero_le_one]
  have hφ_lip : ∀ x y : V, G.Adj x y → |φ x - φ y| ≤ 1 / (2 * R : ℝ) := by
    intro x y hadj
    have h1 : G.dist x y ≤ 1 := G.dist_le (Walk.cons hadj Walk.nil)
    have h2 : G.dist y x ≤ 1 := G.dist_le (Walk.cons hadj.symm Walk.nil)
    have hd1 : G.dist x₀ x ≤ G.dist x₀ y + 1 :=
      (hconn.dist_triangle (v := y)).trans (Nat.add_le_add_left h2 _)
    have hd2 : G.dist x₀ y ≤ G.dist x₀ x + 1 :=
      (hconn.dist_triangle (v := x)).trans (Nat.add_le_add_left h1 _)
    have hdiff : |(((4 * R : ℝ) - (G.dist x₀ x : ℝ)) / (2 * R : ℝ)) -
        (((4 * R : ℝ) - (G.dist x₀ y : ℝ)) / (2 * R : ℝ))| ≤ 1 / (2 * R : ℝ) := by
      have heq : (((4 * R : ℝ) - (G.dist x₀ x : ℝ)) / (2 * R : ℝ)) -
          (((4 * R : ℝ) - (G.dist x₀ y : ℝ)) / (2 * R : ℝ)) =
          ((G.dist x₀ y : ℝ) - (G.dist x₀ x : ℝ)) / (2 * R : ℝ) := by ring
      rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (R : ℝ))]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_le]
      have hd1R : (G.dist x₀ x : ℝ) ≤ (G.dist x₀ y : ℝ) + 1 := by exact_mod_cast hd1
      have hd2R : (G.dist x₀ y : ℝ) ≤ (G.dist x₀ x : ℝ) + 1 := by exact_mod_cast hd2
      constructor <;> linarith
    have hclamp : ∀ a b : ℝ, |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
      intro a b
      have hmax : |max 0 a - max 0 b| ≤ |a - b| := by
        rw [abs_le]; constructor <;>
          cases le_total 0 a <;> cases le_total 0 b <;>
          simp only [max_eq_left, max_eq_right, *] <;>
          linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      have hmin : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |max 0 a - max 0 b| := by
        rw [abs_le]; constructor <;>
          cases le_total 1 (max 0 a) <;> cases le_total 1 (max 0 b) <;>
          simp only [min_eq_left, min_eq_right, *] <;>
          linarith [le_abs_self (max 0 a - max 0 b), neg_le_abs (max 0 a - max 0 b)]
      exact hmin.trans hmax
    exact (hclamp _ _).trans hdiff
  -- Harmonicity identity on B4: ∑_{u ∈ B4} ∑_{v ∈ B4, v ~ u} (φ u^2 f u)(f u - f v) = 0
  have hharm_sum : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u),
      φ u ^ 2 * f u * (f u - f v) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    by_cases hφu : φ u = 0
    · refine Finset.sum_eq_zero fun v _ ↦ by simp [hφu]
    · -- Since φ u ≠ 0, d(x₀, u) < 4R, so ALL neighbors of u lie in B4!
      have hdu : G.dist x₀ u < 4 * R := by
        by_contra hge
        exact hφu (hφ_zero u (by omega))
      have hfilt_eq : B4.filter (G.Adj u) = G.neighborFinset u := by
        ext v
        simp only [Finset.mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
        intro hadj
        rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
          ← (hconn x₀ v).coe_dist_eq_edist]
        refine Nat.cast_le.mpr ?_
        have h1 : G.dist u v ≤ 1 := G.dist_le (Walk.cons hadj Walk.nil)
        have htri : G.dist x₀ v ≤ G.dist x₀ u + G.dist u v := hconn.dist_triangle
        omega
      rw [hfilt_eq]
      have hzero : ∑ v ∈ G.neighborFinset u, (f u - f v) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          card_neighborFinset_eq_degree, hf u, sub_self]
      rw [← Finset.mul_sum, hzero, mul_zero]
  -- Symmetrize to get ∑_{u, v ∈ B4, u ~ v} (φ u^2 f u - φ v^2 f v)(f u - f v) = 0
  have hsymm : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u),
      (φ u ^ 2 * f u - φ v ^ 2 * f v) * (f u - f v) = 0 := by
    have hswap : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), φ v ^ 2 * f v * (f u - f v) =
        -(∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), φ u ^ 2 * f u * (f u - f v)) := by
      have h1 : ∀ u, ∑ v ∈ B4.filter (G.Adj u), φ v ^ 2 * f v * (f u - f v) =
          ∑ v ∈ B4, if G.Adj u v then φ v ^ 2 * f v * (f u - f v) else 0 := fun u ↦ by
        rw [Finset.sum_filter]
      have h2 : ∀ u, ∑ v ∈ B4.filter (G.Adj u), φ u ^ 2 * f u * (f u - f v) =
          ∑ v ∈ B4, if G.Adj u v then φ u ^ 2 * f u * (f u - f v) else 0 := fun u ↦ by
        rw [Finset.sum_filter]
      simp_rw [h1, h2]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v
      · have hsym : G.Adj v u := hadj.symm
        simp only [hadj, hsym, ↓reduceIte]; ring
      · have hsym : ¬ G.Adj v u := fun h ↦ hadj h.symm
        simp [hadj, hsym]
    have hsplit : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u),
        (φ u ^ 2 * f u - φ v ^ 2 * f v) * (f u - f v) =
        (∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), φ u ^ 2 * f u * (f u - f v)) -
          (∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), φ v ^ 2 * f v * (f u - f v)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hsplit, hswap, hharm_sum]; ring
  -- Apply algebraic identity to every edge (u, v) in B4
  have hmain : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), (φ u ^ 2 + φ v ^ 2) * (f u - f v) ^ 2 ≤
      4 * ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), (φ u - φ v) ^ 2 * (f u ^ 2 + f v ^ 2) := by
    have hstep : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), (φ u ^ 2 + φ v ^ 2) * (f u - f v) ^ 2 ≤
        ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u),
          (4 * (φ u ^ 2 * f u - φ v ^ 2 * f v) * (f u - f v) +
            4 * (φ u - φ v) ^ 2 * (f u ^ 2 + f v ^ 2)) :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        caccioppoli_algebra (φ u) (φ v) (f u) (f v)
    refine hstep.trans (le_of_eq ?_)
    simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hsymm' : ∑ x ∈ B4, ∑ x_1 ∈ B4.filter (G.Adj x),
        (φ x ^ 2 * f x - φ x_1 ^ 2 * f x_1) * (f x - f x_1) = 0 := hsymm
    rw [hsymm', mul_zero, zero_add]
  -- Lower bound LHS by 2 * ∑_{u, v ∈ B2, u ~ v} (f u - f v)^2
  have hB2_sub_B4 : B2 ⊆ B4 := by
    intro x hx
    rw [mem_ballFinset, mem_vertexMetricBall] at hx ⊢
    exact hx.trans (Nat.cast_le.mpr (by omega))
  have hLHS : 2 * ∑ u ∈ B2, ∑ v ∈ B2.filter (G.Adj u), (f u - f v) ^ 2 ≤
      ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), (φ u ^ 2 + φ v ^ 2) * (f u - f v) ^ 2 := by
    calc 2 * ∑ u ∈ B2, ∑ v ∈ B2.filter (G.Adj u), (f u - f v) ^ 2
        = ∑ u ∈ B2, ∑ v ∈ B2.filter (G.Adj u), (φ u ^ 2 + φ v ^ 2) * (f u - f v) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [hφ_one u hu, hφ_one v (Finset.mem_filter.mp hv).1]; ring
      _ ≤ ∑ u ∈ B2, ∑ v ∈ B4.filter (G.Adj u), (φ u ^ 2 + φ v ^ 2) * (f u - f v) ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ hB2_sub_B4) fun _ _ _ ↦ by positivity
      _ ≤ ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), (φ u ^ 2 + φ v ^ 2) * (f u - f v) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hB2_sub_B4 fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by positivity
  -- Upper bound RHS using |φ u - φ v| ≤ 1/(2R) and symmetry (u, v) ↔ (v, u)
  have hRHS : 4 * ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u),
      (φ u - φ v) ^ 2 * (f u ^ 2 + f v ^ 2) ≤
      2 * ((Δ : ℝ) / (R : ℝ) ^ 2 * ∑ x ∈ B4, f x ^ 2) := by
    have hlip_sum : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u),
        (φ u - φ v) ^ 2 * (f u ^ 2 + f v ^ 2) ≤
        (1 / (2 * R : ℝ)) ^ 2 * ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), (f u ^ 2 + f v ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hadj : G.Adj u v := (Finset.mem_filter.mp hv).2
      have hsq : (φ u - φ v) ^ 2 ≤ (1 / (2 * R : ℝ)) ^ 2 := by
        rw [← sq_abs (φ u - φ v)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hφ_lip u v hadj) 2
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    have hdeg_sum : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), (f u ^ 2 + f v ^ 2) ≤
        2 * (Δ : ℝ) * ∑ u ∈ B4, f u ^ 2 := by
      have hsym_f : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), f v ^ 2 =
          ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), f u ^ 2 := by
        have h1 : ∀ u, ∑ v ∈ B4.filter (G.Adj u), f v ^ 2 =
            ∑ v ∈ B4, if G.Adj u v then f v ^ 2 else 0 := fun u ↦ by rw [Finset.sum_filter]
        have h2 : ∀ u, ∑ v ∈ B4.filter (G.Adj u), f u ^ 2 =
            ∑ v ∈ B4, if G.Adj u v then f u ^ 2 else 0 := fun u ↦ by rw [Finset.sum_filter]
        simp_rw [h1, h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hadj : G.Adj u v
        · simp [hadj, hadj.symm]
        · have hsym : ¬ G.Adj v u := fun h ↦ hadj h.symm
          simp [hadj, hsym]
      have hsplit : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), (f u ^ 2 + f v ^ 2) =
          2 * ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), f u ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        rw [hsym_f]; ring
      rw [hsplit]
      have hle_deg : ∑ u ∈ B4, ∑ v ∈ B4.filter (G.Adj u), f u ^ 2 ≤
          (Δ : ℝ) * ∑ u ∈ B4, f u ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (B4.filter (G.Adj u)).card ≤ Δ := by
          have hsub : B4.filter (G.Adj u) ⊆ G.neighborFinset u := fun v hv ↦
            (mem_neighborFinset G u v).mpr (Finset.mem_filter.mp hv).2
          have h1 : (B4.filter (G.Adj u)).card ≤ G.degree u := by
            rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
          have h2 : G.degree u ≤ Δ := by
            have hle := hΔ u
            rw [← G.coe_neighborFinset u, Set.encard_coe_eq_coe_finsetCard,
              card_neighborFinset_eq_degree] at hle
            exact Nat.cast_le.mp hle
          exact h1.trans h2
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
      linarith
    have hcomb := mul_le_mul_of_nonneg_left (hlip_sum.trans
      (mul_le_mul_of_nonneg_left hdeg_sum (by positivity))) (by positivity : (0 : ℝ) ≤ 4)
    refine hcomb.trans (le_of_eq ?_)
    field_simp [hRpos.ne']
    ring
  linarith

end Caccioppoli

/-! ### 3. Simultaneous Diagonalization and Trace-Determinant Bound -/

section SimultaneousDiag

/-- For any real symmetric positive-definite matrix `M`, `0 < det M ≤ (trace M) ^ N`. -/
theorem posDef_det_pos_and_le_trace_pow {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    0 < M.det ∧ M.det ≤ M.trace ^ N := by
  have hH : M.IsHermitian := hM.isHermitian
  have hdet : M.det = ∏ i : Fin N, hH.eigenvalues i := by
    simpa using hH.det_eq_prod_eigenvalues
  have heig_pos : ∀ i : Fin N, 0 < hH.eigenvalues i := fun i ↦ hM.eigenvalues_pos i
  have htr : M.trace = ∑ i : Fin N, hH.eigenvalues i := by
    have hspec := hH.spectral_theorem
    conv_lhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  refine ⟨by rw [hdet]; exact Finset.prod_pos fun i _ ↦ heig_pos i, ?_⟩
  rw [hdet, htr]
  calc ∏ i : Fin N, hH.eigenvalues i
      ≤ ∏ _ : Fin N, ∑ j : Fin N, hH.eigenvalues j :=
        Finset.prod_le_prod₀ (fun i _ ↦ (heig_pos i).le) fun i _ ↦
          Finset.single_le_sum (fun j _ ↦ (heig_pos j).le) (Finset.mem_univ i)
    _ = (∑ j : Fin N, hH.eigenvalues j) ^ N := by simp

/-- **Simultaneous congruence diagonalization** of two real positive-definite matrices `M₁ ≤ M₂`:
there exist an invertible matrix `P` and eigenvalues `μ i ≥ 1` such that `Pᵀ M₁ P = 1`,
`Pᵀ M₂ P = diagonal μ`, and `det M₂ = (∏ i, μ i) * det M₁`. -/
theorem exists_simultaneous_diag_posDef {N : ℕ} {M₁ M₂ : Matrix (Fin N) (Fin N) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef)
    (hle : ∀ c : Fin N → ℝ, dotProduct c (M₁ *ᵥ c) ≤ dotProduct c (M₂ *ᵥ c)) :
    ∃ (P : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ),
      Pᵀ * M₁ * P = 1 ∧ Pᵀ * M₂ * P = Matrix.diagonal μ ∧
        (∀ i, 1 ≤ μ i) ∧ M₂.det = (∏ i, μ i) * M₁.det := by
  have hH₁ : M₁.IsHermitian := hM₁.isHermitian
  let U₁ : Matrix (Fin N) (Fin N) ℝ := hH₁.eigenvectorUnitary
  have hU₁_diag : U₁ᵀ * M₁ * U₁ = Matrix.diagonal hH₁.eigenvalues := by
    have h := hH₁.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U₁, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let D₁ : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal fun i ↦ (Real.sqrt (hH₁.eigenvalues i))⁻¹
  let S : Matrix (Fin N) (Fin N) ℝ := U₁ * D₁
  have hS_M₁ : Sᵀ * M₁ * S = 1 := by
    have hD₁T : D₁ᵀ = D₁ := Matrix.diagonal_transpose _
    calc Sᵀ * M₁ * S = D₁ * (U₁ᵀ * M₁ * U₁) * D₁ := by
          simp only [S, Matrix.transpose_mul, hD₁T, Matrix.mul_assoc]
      _ = D₁ * Matrix.diagonal hH₁.eigenvalues * D₁ := by rw [hU₁_diag]
      _ = Matrix.diagonal (fun i ↦ (Real.sqrt (hH₁.eigenvalues i))⁻¹ * hH₁.eigenvalues i *
            (Real.sqrt (hH₁.eigenvalues i))⁻¹) := by
          simp only [D₁, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
          rw [← Matrix.diagonal_one]
          congr 1; ext i
          have hpos : 0 < hH₁.eigenvalues i := hM₁.eigenvalues_pos i
          have hsq : Real.sqrt (hH₁.eigenvalues i) * Real.sqrt (hH₁.eigenvalues i) =
              hH₁.eigenvalues i := Real.mul_self_sqrt hpos.le
          have hne : Real.sqrt (hH₁.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          field_simp [hne]
          linarith
  have hS_det_ne : S.det ≠ 0 := by
    intro h0
    have h1 : (Sᵀ * M₁ * S).det = 1 := by rw [hS_M₁, Matrix.det_one]
    simp [Matrix.det_mul, h0] at h1
  let C : Matrix (Fin N) (Fin N) ℝ := Sᵀ * M₂ * S
  have hC_posDef : C.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · change Cᴴ = C
      simp only [C, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
      have hM₂T : M₂ᵀ = M₂ := hM₂.isHermitian.eq
      rw [hM₂T]
    · have hSx_ne : S *ᵥ x ≠ 0 := by
        intro h0
        have hinv : S⁻¹ *ᵥ (S *ᵥ x) = 0 := by rw [h0, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS_det_ne),
          Matrix.one_mulVec] at hinv
        exact hx hinv
      have hquad : dotProduct (star x) (C *ᵥ x) =
          dotProduct (star (S *ᵥ x)) (M₂ *ᵥ (S *ᵥ x)) := by
        calc dotProduct (star x) (C *ᵥ x)
            = dotProduct x (Sᵀ *ᵥ (M₂ *ᵥ (S *ᵥ x))) := by
              simp only [C, star_trivial, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = dotProduct (star (S *ᵥ x)) (M₂ *ᵥ (S *ᵥ x)) := by
              simp only [star_trivial, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hquad]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hM₂).2 hSx_ne
  have hHC : C.IsHermitian := hC_posDef.isHermitian
  let U₂ : Matrix (Fin N) (Fin N) ℝ := hHC.eigenvectorUnitary
  have hU₂_orth : U₂ᵀ * U₂ = 1 := by
    simpa [U₂, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hHC.eigenvectorUnitary
  have hU₂_diag : U₂ᵀ * C * U₂ = Matrix.diagonal hHC.eigenvalues := by
    have h := hHC.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U₂, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let P : Matrix (Fin N) (Fin N) ℝ := S * U₂
  let μ : Fin N → ℝ := hHC.eigenvalues
  have hPM₁ : Pᵀ * M₁ * P = 1 := by
    calc Pᵀ * M₁ * P = U₂ᵀ * (Sᵀ * M₁ * S) * U₂ := by
          simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U₂ᵀ * 1 * U₂ := by rw [hS_M₁]
      _ = 1 := by rw [Matrix.mul_one, hU₂_orth]
  have hPM₂ : Pᵀ * M₂ * P = Matrix.diagonal μ := by
    calc Pᵀ * M₂ * P = U₂ᵀ * C * U₂ := by
          simp only [P, C, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal μ := hU₂_diag
  have hμ_ge : ∀ i, 1 ≤ μ i := by
    intro i
    let e : Fin N → ℝ := Pi.single i 1
    let c : Fin N → ℝ := P *ᵥ e
    have h1 : dotProduct c (M₁ *ᵥ c) = 1 := by
      calc dotProduct (P *ᵥ e) (M₁ *ᵥ (P *ᵥ e))
          = dotProduct (e ᵥ* Pᵀ) (M₁ *ᵥ (P *ᵥ e)) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct e (Pᵀ *ᵥ (M₁ *ᵥ (P *ᵥ e))) := (Matrix.dotProduct_mulVec e Pᵀ _).symm
        _ = dotProduct e ((Pᵀ * M₁ * P) *ᵥ e) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct e e := by rw [hPM₁, Matrix.one_mulVec]
        _ = 1 := by simp [e]
    have h2 : dotProduct c (M₂ *ᵥ c) = μ i := by
      calc dotProduct (P *ᵥ e) (M₂ *ᵥ (P *ᵥ e))
          = dotProduct (e ᵥ* Pᵀ) (M₂ *ᵥ (P *ᵥ e)) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct e (Pᵀ *ᵥ (M₂ *ᵥ (P *ᵥ e))) := (Matrix.dotProduct_mulVec e Pᵀ _).symm
        _ = dotProduct e ((Pᵀ * M₂ * P) *ᵥ e) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct e (Matrix.diagonal μ *ᵥ e) := by rw [hPM₂]
        _ = μ i := by simp [e]
    rw [← h1, ← h2]
    exact hle c
  have hdet : M₂.det = (∏ i, μ i) * M₁.det := by
    have hd1 : P.det * P.det * M₁.det = 1 := by
      have h := congrArg Matrix.det hPM₁
      simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      linarith
    have hd2 : P.det * P.det * M₂.det = ∏ i, μ i := by
      have h := congrArg Matrix.det hPM₂
      simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h
      linarith
    have hP2_ne : P.det * P.det ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hd1; exact zero_ne_one hd1
    have hM₁_ne : M₁.det ≠ 0 := (posDef_det_pos_and_le_trace_pow hM₁).1.ne'
    have hmul : P.det * P.det * M₂.det = P.det * P.det * ((∏ i, μ i) * M₁.det) := by
      calc P.det * P.det * M₂.det = ∏ i, μ i := hd2
        _ = (∏ i, μ i) * 1 := (mul_one _).symm
        _ = (∏ i, μ i) * (P.det * P.det * M₁.det) := by rw [← hd1]
        _ = P.det * P.det * ((∏ i, μ i) * M₁.det) := by ring
    exact mul_left_cancel₀ hP2_ne hmul
  exact ⟨P, μ, hPM₁, hPM₂, hμ_ge, hdet⟩

end SimultaneousDiag

end SimpleGraph
