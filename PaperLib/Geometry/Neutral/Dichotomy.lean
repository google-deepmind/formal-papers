module

public import PaperLib.Geometry.Neutral.ParallelPostulate

/-!
# The Euclidean–Hyperbolic Dichotomy, Hyperbolic Neutral Laws, and Model Independence

Euclidean and hyperbolic neutral geometries in `namespace BirkhoffGeometry`, establishing the
universal dichotomy across all neutral geometries, unique parallels and $\pi$-angle sum in
Euclidean neutral geometries, universal positive angular defect, acute Saccheri summit and Lambert
fourth angles, AAA triangle congruence, and universal multiple parallels in hyperbolic neutral
geometries, explicit Beltrami–Klein chord and metric formulas, and the axiomatic independence of
Playfair's parallel postulate via the Euclidean, hyperboloid, and Beltrami–Klein plane models.

## Main declarations

- `BirkhoffGeometry.IsEuclideanNeutralGeometry`, `BirkhoffGeometry.IsHyperbolicNeutralGeometry`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.existsUnique_areDisjointParallel_mem`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.triangleAngleSum_eq_pi`.
- `BirkhoffGeometry.IsNeutralGeometry.isEuclideanNeutralGeometry_or_isHyperbolicNeutralGeometry`,
  `BirkhoffGeometry.not_isEuclideanNeutralGeometry_and_isHyperbolicNeutralGeometry`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.angularDefect_pos`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.summit_ang_lt_pi_div_two_of_isSaccheriQuad`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.ang_lt_pi_div_two_of_isLambertQuad`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.satisfiesAAACongruence`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.exists_two_areDisjointParallel_mem`.
- `BirkhoffGeometry.not_areCollinear_hyperboloidPlane_stdTriple`,
  `BirkhoffGeometry.lorentzCross_mem_tangent_and_unit`,
  `BirkhoffGeometry.hyperboloidGeodesic_eq_param_set`,
  `BirkhoffGeometry.isRulerFor_arsinh_hyperboloidGeodesic`,
  `BirkhoffGeometry.kleinPlaneDist_apply`, `BirkhoffGeometry.mem_kleinPlaneLines_iff_chord`,
  `BirkhoffGeometry.isEuclideanNeutralGeometry_euclideanPlane`,
  `BirkhoffGeometry.isHyperbolicNeutralGeometry_hyperboloidPlane`,
  `BirkhoffGeometry.isHyperbolicNeutralGeometry_kleinPlane`,
  `BirkhoffGeometry.playfair_independent_of_neutralGeometry`.
-/

@[expose] public section

open PaperLib.Geometry.Hyperbolic
namespace BirkhoffGeometry

section Definitions
variable {P : Type*}
/-- A structure $(L, d, \mathrm{ang})$ is a *Euclidean neutral geometry* if it is a neutral
geometry satisfying Playfair's postulate. -/
def IsEuclideanNeutralGeometry (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) : Prop :=
  IsNeutralGeometry L d ang ∧ SatisfiesPlayfair L

/-- Definitional unfolding of `BirkhoffGeometry.IsEuclideanNeutralGeometry`. -/
lemma isEuclideanNeutralGeometry_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    IsEuclideanNeutralGeometry L d ang = (IsNeutralGeometry L d ang ∧ SatisfiesPlayfair L) := rfl

/-- Characterization of `BirkhoffGeometry.IsEuclideanNeutralGeometry` as neutral geometry plus
Playfair's postulate. -/
@[simp, grind =] lemma isEuclideanNeutralGeometry_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} :
    IsEuclideanNeutralGeometry L d ang ↔ IsNeutralGeometry L d ang ∧ SatisfiesPlayfair L := Iff.rfl

/-- Every Euclidean neutral geometry is a neutral geometry. -/
theorem IsEuclideanNeutralGeometry.isNeutralGeometry {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hE : IsEuclideanNeutralGeometry L d ang) :
    IsNeutralGeometry L d ang := (isEuclideanNeutralGeometry_iff.mp hE).1

/-- Every Euclidean neutral geometry satisfies Playfair's postulate. -/
theorem IsEuclideanNeutralGeometry.satisfiesPlayfair {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hE : IsEuclideanNeutralGeometry L d ang) :
    SatisfiesPlayfair L := (isEuclideanNeutralGeometry_iff.mp hE).2

/-- A structure $(L, d, \mathrm{ang})$ is a *hyperbolic neutral geometry* if it is a neutral
geometry failing Playfair's postulate. -/
def IsHyperbolicNeutralGeometry (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) : Prop :=
  IsNeutralGeometry L d ang ∧ ¬ SatisfiesPlayfair L

/-- Definitional unfolding of `BirkhoffGeometry.IsHyperbolicNeutralGeometry`. -/
lemma isHyperbolicNeutralGeometry_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    IsHyperbolicNeutralGeometry L d ang =
      (IsNeutralGeometry L d ang ∧ ¬ SatisfiesPlayfair L) := rfl

/-- Characterization of `BirkhoffGeometry.IsHyperbolicNeutralGeometry` as neutral geometry failing
Playfair's postulate. -/
@[simp, grind =] lemma isHyperbolicNeutralGeometry_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} : IsHyperbolicNeutralGeometry L d ang ↔
      IsNeutralGeometry L d ang ∧ ¬ SatisfiesPlayfair L := Iff.rfl

/-- Every hyperbolic neutral geometry is a neutral geometry. -/
theorem IsHyperbolicNeutralGeometry.isNeutralGeometry {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hH : IsHyperbolicNeutralGeometry L d ang) :
    IsNeutralGeometry L d ang := (isHyperbolicNeutralGeometry_iff.mp hH).1

/-- Every hyperbolic neutral geometry fails Playfair's postulate. -/
theorem IsHyperbolicNeutralGeometry.not_satisfiesPlayfair {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hH : IsHyperbolicNeutralGeometry L d ang) :
    ¬ SatisfiesPlayfair L := (isHyperbolicNeutralGeometry_iff.mp hH).2
end Definitions

section Pullback
variable {P₁ P₂ : Type*} (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
  (ang₂ : P₂ → P₂ → P₂ → ℝ)
/-- Pullback along a bijection preserves and reflects
`BirkhoffGeometry.IsEuclideanNeutralGeometry`. -/
theorem isEuclideanNeutralGeometry_comap :
    IsEuclideanNeutralGeometry (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) ↔
      IsEuclideanNeutralGeometry L₂ d₂ ang₂ := by
  simp only [isEuclideanNeutralGeometry_iff, isNeutralGeometry_comapLines, satisfiesPlayfair_comap]

/-- Pullback along a bijection preserves and reflects
`BirkhoffGeometry.IsHyperbolicNeutralGeometry`. -/
theorem isHyperbolicNeutralGeometry_comap :
    IsHyperbolicNeutralGeometry (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) ↔
      IsHyperbolicNeutralGeometry L₂ d₂ ang₂ := by
  simp only [isHyperbolicNeutralGeometry_iff, isNeutralGeometry_comapLines, satisfiesPlayfair_comap]
end Pullback

section DichotomyAndHyperbolic
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
/-- In any Euclidean neutral geometry, for every $l \in L$ and $p \notin l$, there exists a unique
line containing $p$ that is disjointly parallel to $l$. -/
theorem IsEuclideanNeutralGeometry.existsUnique_areDisjointParallel_mem
    (hE : IsEuclideanNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) :
    ∃! m : Set P, p ∈ m ∧ AreDisjointParallel L l m := by
  obtain ⟨m, hpm, hpar⟩ := hE.isNeutralGeometry.exists_areDisjointParallel_mem hl hp
  exact ⟨m, ⟨hpm, hpar⟩, fun m' ⟨hpm', hpar'⟩ ↦
    (satisfiesPlayfair_iff.mp hE.satisfiesPlayfair) l hl p hp m' m hpm' hpm hpar' hpar⟩

/-- In any Euclidean neutral geometry, every non-collinear triangle has angle sum $\pi$. -/
theorem IsEuclideanNeutralGeometry.triangleAngleSum_eq_pi
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    triangleAngleSum ang a b c = Real.pi :=
  hasZeroAngularDefect_iff_triangleAngleSum_eq_pi.mp
    (hE.isNeutralGeometry.satisfiesPlayfair_iff_hasZeroAngularDefect.mp hE.satisfiesPlayfair)
    a b c hnc

/-- **Universal Euclidean–Hyperbolic Dichotomy**: every neutral geometry is either Euclidean or
hyperbolic. -/
theorem IsNeutralGeometry.isEuclideanNeutralGeometry_or_isHyperbolicNeutralGeometry
    (hN : IsNeutralGeometry L d ang) :
    IsEuclideanNeutralGeometry L d ang ∨ IsHyperbolicNeutralGeometry L d ang :=
  (em (SatisfiesPlayfair L)).imp (fun hp ↦ isEuclideanNeutralGeometry_iff.mpr ⟨hN, hp⟩)
    (fun hnp ↦ isHyperbolicNeutralGeometry_iff.mpr ⟨hN, hnp⟩)

/-- No structure is simultaneously a Euclidean neutral geometry and a hyperbolic neutral
geometry. -/
theorem not_isEuclideanNeutralGeometry_and_isHyperbolicNeutralGeometry :
    ¬ (IsEuclideanNeutralGeometry L d ang ∧ IsHyperbolicNeutralGeometry L d ang) :=
  fun h ↦ h.2.not_satisfiesPlayfair h.1.satisfiesPlayfair

/-- In any hyperbolic neutral geometry, every non-collinear triple has strictly positive angular
defect ($\delta(a, b, c) > 0$). -/
theorem IsHyperbolicNeutralGeometry.angularDefect_pos
    (hH : IsHyperbolicNeutralGeometry L d ang) {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    0 < angularDefect ang a b c := by
  have hN := hH.isNeutralGeometry
  have hne : angularDefect ang a b c ≠ 0 := fun h0 ↦ by
    have hiff : SatisfiesPlayfair L ↔
        ∃ x y z : P, ¬ AreCollinear L x y z ∧ angularDefect ang x y z = 0 :=
      hN.parallel_postulate_tfae.out 1 5
    exact hH.not_satisfiesPlayfair (hiff.mpr ⟨a, b, c, hnc, h0⟩)
  exact lt_of_le_of_ne (hN.angularDefect_nonneg hnc) hne.symm

/-- In any hyperbolic neutral geometry, every non-collinear triple has angle sum strictly less than
$\pi$ ($\sigma(a, b, c) < \pi$). -/
theorem IsHyperbolicNeutralGeometry.triangleAngleSum_lt_pi
    (hH : IsHyperbolicNeutralGeometry L d ang) {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    triangleAngleSum ang a b c < Real.pi := by
  have hpos := hH.angularDefect_pos hnc; rw [angularDefect_def] at hpos; linarith

/-- In any hyperbolic neutral geometry, the left summit angle of every Saccheri quadrilateral is
strictly less than $\pi / 2$. -/
theorem IsHyperbolicNeutralGeometry.summit_ang_lt_pi_div_two_of_isSaccheriQuad
    (hH : IsHyperbolicNeutralGeometry L d ang) {a b c d_pt : P}
    (hS : IsSaccheriQuad L d ang a b c d_pt) : ang a d_pt c < Real.pi / 2 := by
  have hN := hH.isNeutralGeometry
  obtain ⟨hnc₁, hnc₂⟩ := hN.not_areCollinear_diags_of_isSaccheriQuad hS
  linarith [hN.two_mul_summit_ang_add_pi_eq_of_isSaccheriQuad hS,
    hH.triangleAngleSum_lt_pi hnc₁, hH.triangleAngleSum_lt_pi hnc₂]

/-- In any hyperbolic neutral geometry, the right summit angle of every Saccheri quadrilateral is
strictly less than $\pi / 2$. -/
theorem IsHyperbolicNeutralGeometry.summit_ang_right_lt_pi_div_two_of_isSaccheriQuad
    (hH : IsHyperbolicNeutralGeometry L d ang) {a b c d_pt : P}
    (hS : IsSaccheriQuad L d ang a b c d_pt) : ang b c d_pt < Real.pi / 2 :=
  (hH.isNeutralGeometry.summit_ang_eq_of_isSaccheriQuad hS).symm ▸
    hH.summit_ang_lt_pi_div_two_of_isSaccheriQuad hS

/-- In any hyperbolic neutral geometry, the fourth angle of every Lambert quadrilateral is strictly
less than $\pi / 2$. -/
theorem IsHyperbolicNeutralGeometry.ang_lt_pi_div_two_of_isLambertQuad
    (hH : IsHyperbolicNeutralGeometry L d ang) {a b c d_pt : P}
    (hLmb : IsLambertQuad L d ang a b c d_pt) : ang c d_pt a < Real.pi / 2 := by
  have hN := hH.isNeutralGeometry
  have hne : ang c d_pt a ≠ Real.pi / 2 := fun h0 ↦ hH.not_satisfiesPlayfair
    (hN.satisfiesPlayfair_iff_exists_isRectangle.mpr
      ⟨a, b, c, d_pt, isRectangle_iff.mpr ⟨hLmb, h0⟩⟩)
  exact lt_of_le_of_ne (hN.ang_le_pi_div_two_of_isLambertQuad hLmb) hne

/-- Every hyperbolic neutral geometry satisfies Angle-Angle-Angle (AAA) triangle congruence. -/
theorem IsHyperbolicNeutralGeometry.satisfiesAAACongruence
    (hH : IsHyperbolicNeutralGeometry L d ang) : SatisfiesAAACongruence L d ang :=
  not_not.mp fun hnaaa ↦ hH.not_satisfiesPlayfair
    (hH.isNeutralGeometry.satisfiesPlayfair_iff_not_satisfiesAAACongruence.mpr hnaaa)

/-- In any hyperbolic neutral geometry, for *every* line $l \in L$ and *every* external point
$p \notin l$, there exist two distinct lines $m_1 \neq m_2$ in $L$ containing $p$ both disjointly
parallel to $l$. -/
theorem IsHyperbolicNeutralGeometry.exists_two_areDisjointParallel_mem
    (hH : IsHyperbolicNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) :
    ∃ m₁ m₂ : Set P, m₁ ≠ m₂ ∧ p ∈ m₁ ∧ p ∈ m₂ ∧
      AreDisjointParallel L l m₁ ∧ AreDisjointParallel L l m₂ := by
  have hiff : SatisfiesPlayfair L ↔ ∃ l₀ ∈ L, ∃ p₀, p₀ ∉ l₀ ∧
      ∀ m₁ m₂, p₀ ∈ m₁ → p₀ ∈ m₂ → AreDisjointParallel L l₀ m₁ →
        AreDisjointParallel L l₀ m₂ → m₁ = m₂ :=
    hH.isNeutralGeometry.parallel_postulate_tfae.out 1 2
  have hnot2 := mt hiff.mpr hH.not_satisfiesPlayfair
  push Not at hnot2
  obtain ⟨m₁, m₂, hp₁, hp₂, hpar₁, hpar₂, hne⟩ := hnot2 l hl p hp
  exact ⟨m₁, m₂, hne, hp₁, hp₂, hpar₁, hpar₂⟩
end DichotomyAndHyperbolic

section ConcreteModelsAndIndependence
open scoped InnerProductSpace
open TauCeti TauCeti.Hyperboloid

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

local notation "H₂" => TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))

private lemma norm_sq_plane (x : E₂) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [pow_two]

/-- Coordinate membership criterion `(t, ![a, b]) ∈ hyperboloid (EuclideanSpace ℝ (Fin 2))`. -/
theorem pair_mem_hyperboloid_plane {t a b : ℝ} (ht : 0 < t) (h : t ^ 2 - (a ^ 2 + b ^ 2) = 1) :
    (t, WithLp.toLp 2 ![a, b]) ∈ hyperboloid E₂ := by
  rw [mem_hyperboloid, minkowskiNormSq_def, norm_sq_plane]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact ⟨ht, h⟩

/-- The explicit coordinate points $(1, 0, 0)$, $(\sqrt{2}, 1, 0)$, and $(\sqrt{2}, 0, 1)$ on
$\mathcal{H}^2$ are non-collinear with respect to `BirkhoffGeometry.hyperboloidPlaneLines`. -/
theorem not_areCollinear_hyperboloidPlane_stdTriple :
    ¬ AreCollinear hyperboloidPlaneLines
      ⟨(1, WithLp.toLp 2 ![0, 0]), pair_mem_hyperboloid_plane one_pos (by norm_num)⟩
      ⟨(Real.sqrt 2, WithLp.toLp 2 ![1, 0]),
        pair_mem_hyperboloid_plane (by positivity)
          (by rw [Real.sq_sqrt zero_le_two]; norm_num)⟩
      ⟨(Real.sqrt 2, WithLp.toLp 2 ![0, 1]),
        pair_mem_hyperboloid_plane (by positivity)
          (by rw [Real.sq_sqrt zero_le_two]; norm_num)⟩ := by
  rintro ⟨_, hmem, h0, h1, h2⟩
  obtain ⟨n, hn, rfl⟩ := mem_hyperboloidPlaneLines_iff.mp hmem
  rw [mem_hyperboloidGeodesic, lorentzForm_plane] at h0 h1 h2
  rw [isSpacelikeUnit_iff, lorentzForm_plane] at hn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
  have hn1 : n.1 = 0 := by linarith
  have hn20 : n.2 0 = 0 := by linear_combination h1 + Real.sqrt 2 * hn1
  have hn21 : n.2 1 = 0 := by linear_combination h2 + Real.sqrt 2 * hn1
  rw [hn1, hn20, hn21] at hn; norm_num at hn

/-- Given `IsSpacelikeUnit n` and $p_0 \in l_n$, the vector $v = p_0 \times_L n$ belongs to the
tangent space $T_{p_0} \mathcal{H}^2$ and satisfies $\langle v, v \rangle_L = 1$. -/
theorem lorentzCross_mem_tangent_and_unit {n : ℝ × E₂} (hn : IsSpacelikeUnit n) {p₀ : H₂}
    (hp₀ : p₀ ∈ hyperboloidGeodesic n) :
    lorentzCross (p₀ : ℝ × E₂) n ∈ tangent p₀ ∧
      lorentzForm (lorentzCross (p₀ : ℝ × E₂) n) (lorentzCross (p₀ : ℝ × E₂) n) = 1 := by
  have hpv : lorentzForm (p₀ : ℝ × E₂) (lorentzCross (p₀ : ℝ × E₂) n) = 0 :=
    lorentzForm_left_lorentzCross _ _
  refine ⟨by rw [mem_tangent]; rw [lorentzForm_apply] at hpv; linarith, ?_⟩
  rw [lorentzForm_lorentzCross_self, mem_hyperboloidGeodesic.mp hp₀, lorentzForm_self_eq_neg_one p₀,
    isSpacelikeUnit_iff.mp hn]; ring

/-- Given `IsSpacelikeUnit n` and $p_0 \in l_n$, the vector $v = p_0 \times_L n$ parametrizes
$l_n = \{(\cosh s) p_0 + (\sinh s) v : s \in \mathbb{R}\}$. -/
theorem hyperboloidGeodesic_eq_param_set {n : ℝ × E₂} (hn : IsSpacelikeUnit n) {p₀ : H₂}
    (hp₀ : p₀ ∈ hyperboloidGeodesic n) :
    hyperboloidGeodesic n = {x : H₂ | ∃ s : ℝ,
      (x : ℝ × E₂) = Real.cosh s • (p₀ : ℝ × E₂) +
        Real.sinh s • lorentzCross (p₀ : ℝ × E₂) n} := by
  obtain ⟨_, hvv⟩ := lorentzCross_mem_tangent_and_unit hn hp₀
  have hpn := mem_hyperboloidGeodesic.mp hp₀; have hnn := isSpacelikeUnit_iff.mp hn
  have hpp := lorentzForm_self_eq_neg_one p₀; set v := lorentzCross (p₀ : ℝ × E₂) n
  have hpv : lorentzForm (p₀ : ℝ × E₂) v = 0 := lorentzForm_left_lorentzCross _ _
  have hvp := (lorentzForm_comm v p₀).trans hpv
  ext x; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · set t := Real.arsinh (lorentzForm (x : ℝ × E₂) v)
    refine ⟨t, ?_⟩
    have hd := decompose_lorentz_frame hpp hnn hpn (x : ℝ × E₂)
    rw [mem_hyperboloidGeodesic.mp hx, zero_smul, add_zero] at hd
    change (x : ℝ × E₂) = (-lorentzForm (x : ℝ × E₂) p₀) • (p₀ : ℝ × E₂) +
      lorentzForm (x : ℝ × E₂) v • v at hd
    have hcosh_x : -lorentzForm (x : ℝ × E₂) p₀ = Real.cosh t := by
      have hx_self := lorentzForm_self_eq_neg_one x; conv_lhs at hx_self => rw [hd]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpp, hvv, hpv, hvp]
        at hx_self
      exact (sq_eq_sq₀ (by linarith [one_le_neg_lorentzForm x p₀]) (Real.cosh_pos t).le).mp
        (by dsimp only [t]; rw [Real.cosh_arsinh, Real.sq_sqrt (by positivity)]; linarith)
    rw [hd, hcosh_x]; dsimp only [t]; rw [Real.sinh_arsinh]
  · rw [mem_hyperboloidGeodesic, hs]
    have hvn : lorentzForm v n = 0 := lorentzForm_lorentzCross_right _ _
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpn, hvn]; ring

/-- Given `IsSpacelikeUnit n` and $p_0 \in l_n$, the map $x \mapsto \mathrm{arsinh}(\langle x,
p_0 \times_L n \rangle_L)$ is a coordinate ruler for `(hyperboloidGeodesic n, hyperboloidDist)`. -/
theorem isRulerFor_arsinh_hyperboloidGeodesic {n : ℝ × E₂} (hn : IsSpacelikeUnit n) {p₀ : H₂}
    (hp₀ : p₀ ∈ hyperboloidGeodesic n) :
    IsRulerFor hyperboloidDist (hyperboloidGeodesic n)
      (fun x ↦ Real.arsinh (lorentzForm (x.val : ℝ × E₂) (lorentzCross (p₀ : ℝ × E₂) n))) := by
  obtain ⟨hv_tan, hvv⟩ := lorentzCross_mem_tangent_and_unit hn hp₀
  set v := lorentzCross (p₀ : ℝ × E₂) n
  have hpv : lorentzForm (p₀ : ℝ × E₂) v = 0 := lorentzForm_left_lorentzCross _ _
  let f : hyperboloidGeodesic n → ℝ := fun x ↦ Real.arsinh (lorentzForm (x.val : ℝ × E₂) v)
  have hdecomp (x : hyperboloidGeodesic n) : x.val =
      perpGeodesicPoint p₀ ⟨v, hv_tan⟩ hvv (f x) := by
    have hmem : x.val ∈ {y : H₂ | ∃ s : ℝ,
        (y : ℝ × E₂) = Real.cosh s • (p₀ : ℝ × E₂) + Real.sinh s • v} := by
      rw [← hyperboloidGeodesic_eq_param_set hn hp₀]; exact x.property
    obtain ⟨s, hs⟩ := hmem
    have hfs : f x = s := by
      dsimp only [f]; rw [hs]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpv, hvv, mul_zero,
        zero_add, mul_one, Real.arsinh_sinh]
    exact Subtype.ext (hs.trans (by rw [hfs, coe_perpGeodesicPoint]))
  refine isDistanceFunction_hyperboloidDist.isRulerFor_of_surjective (fun t ↦ ?_) fun x y ↦ ?_
  · refine ⟨⟨perpGeodesicPoint p₀ ⟨v, hv_tan⟩ hvv t, ?_⟩, ?_⟩
    · rw [hyperboloidGeodesic_eq_param_set hn hp₀, Set.mem_ofPred_eq]
      exact ⟨t, coe_perpGeodesicPoint p₀ ⟨v, hv_tan⟩ hvv t⟩
    · dsimp only [f]; rw [coe_perpGeodesicPoint]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpv, hvv, mul_zero,
        zero_add, mul_one, Real.arsinh_sinh]
  · have hdist := HyperboloidSpace.dist_geodesicLine (HyperboloidSpace.ofHyperboloid p₀)
      ⟨v, hv_tan⟩ hvv (f x) (f y)
    rw [HyperboloidSpace.dist_eq] at hdist
    have heq (s : ℝ) : (HyperboloidSpace.geodesicLine (HyperboloidSpace.ofHyperboloid p₀)
        ⟨v, hv_tan⟩ hvv s).toHyperboloid = perpGeodesicPoint p₀ ⟨v, hv_tan⟩ hvv s :=
      Subtype.ext (by rw [HyperboloidSpace.val_geodesicLine, coe_perpGeodesicPoint]; rfl)
    rw [heq (f x), heq (f y), ← hdecomp x, ← hdecomp y] at hdist; exact hdist.symm

private lemma e2_orth_decomp {w : E₂} (hw : 0 < w 0 ^ 2 + w 1 ^ 2) (z : E₂)
    (hz : z 0 * w 0 + z 1 * w 1 = 0) :
    z = (((z 0 * (-w 1) + z 1 * w 0) / (w 0 ^ 2 + w 1 ^ 2)) : ℝ) • WithLp.toLp 2 ![-w 1, w 0] := by
  ext i; fin_cases i <;> (simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.zero_eta, Fin.mk_one, smul_eq_mul]; field_simp [hw.ne'])
  · linear_combination w 0 * hz
  · linear_combination w 1 * hz

/-- Explicit Beltrami–Klein `arcosh` distance formula for `BirkhoffGeometry.kleinPlaneDist`. -/
theorem kleinPlaneDist_apply (u v : KleinBall (EuclideanSpace ℝ (Fin 2))) :
    kleinPlaneDist u v = Real.arcosh ((1 - ⟪u.toBall.val, v.toBall.val⟫_ℝ) /
      Real.sqrt ((1 - ‖u.toBall.val‖ ^ 2) * (1 - ‖v.toBall.val‖ ^ 2))) := by
  rw [kleinPlaneDist_eq_dist, KleinBall.dist_eq]

/-- `BirkhoffGeometry.kleinPlaneLines` consists of all nonempty open Euclidean chords of
`KleinBall (EuclideanSpace ℝ (Fin 2))`. -/
theorem mem_kleinPlaneLines_iff_chord
    {l : Set (KleinBall (EuclideanSpace ℝ (Fin 2)))} :
    l ∈ kleinPlaneLines ↔ l.Nonempty ∧
      ∃ p₀ v : E₂, v ≠ 0 ∧ l = {u : KleinBall E₂ | ∃ t : ℝ, u.toBall.val = p₀ + t • v} := by
  have hinn (x y : E₂) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hgeod (n₀ : ℝ) (nb : E₂) (u : KleinBall E₂) :
      kleinToHyperboloidEquiv u ∈ hyperboloidGeodesic (n₀, nb) ↔ ⟪u.toBall.val, nb⟫_ℝ = n₀ := by
    rw [mem_hyperboloidGeodesic, kleinToHyperboloidEquiv_apply, val_hyperboloidToKlein_symm,
      lorentzForm_apply, real_inner_smul_left]
    have hs : 0 < (Real.sqrt (1 - ‖u.toBall.val‖ ^ 2))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr u.one_sub_norm_sq_pos)
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h]; ring⟩
  refine ⟨fun hl ↦ ⟨isNeutralGeometry_kleinPlane.1.1.1.1.nonempty_of_mem hl, ?_⟩,
    fun ⟨⟨u₀, hu₀⟩, p₀, v, hv, hleq⟩ ↦ ?_⟩
  · obtain ⟨⟨n₀, nb⟩, hn, hpre⟩ := mem_hyperboloidPlaneLines_iff.mp (mem_kleinPlaneLines_iff.mp hl)
    rw [isSpacelikeUnit_iff, lorentzForm_apply, real_inner_self_eq_norm_sq] at hn
    have hnb : 0 < ‖nb‖ ^ 2 := by linarith [hn, sq_nonneg n₀]
    let p₀ : E₂ := (n₀ / ‖nb‖ ^ 2) • nb; let v : E₂ := WithLp.toLp 2 ![-nb 1, nb 0]
    have hp₀ : ⟪p₀, nb⟫_ℝ = n₀ := by
      dsimp only [p₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ n₀ hnb.ne'
    have hv_nb : ⟪v, nb⟫_ℝ = 0 := by
      rw [hinn]; simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hsq : ‖v‖ ^ 2 = ‖nb‖ ^ 2 := by
        rw [norm_sq_plane, norm_sq_plane]; simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; linarith
    refine ⟨p₀, v, hv_ne, Set.ext fun u ↦ ?_⟩
    have hul := Set.ext_iff.mp hpre (kleinToHyperboloidEquiv u)
    rw [Set.mem_preimage, Equiv.symm_apply_apply, hgeod] at hul; rw [hul, Set.mem_ofPred_eq]
    exact ⟨fun hun ↦ ⟨_, eq_add_of_sub_eq' (e2_orth_decomp (norm_sq_plane nb ▸ hnb) _
      (by rw [← hinn, inner_sub_left, hun, hp₀, sub_self]))⟩,
      fun ⟨t, ht⟩ ↦ by rw [ht, inner_add_left, hp₀, real_inner_smul_left, hv_nb, mul_zero,
        add_zero]⟩
  · have hv_pos : 0 < ‖v‖ ^ 2 := by
      by_contra hle; exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (not_lt.mp hle) (sq_nonneg _))))
    let w : E₂ := WithLp.toLp 2 ![-v 1, v 0]
    have hw_sq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_plane, norm_sq_plane]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    obtain ⟨t₀, ht₀⟩ := hleq ▸ hu₀
    have hvw : ⟪v, w⟫_ℝ = 0 := by
      rw [hinn]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hc_lt : ⟪p₀, w⟫_ℝ ^ 2 < ‖w‖ ^ 2 := by
      have huw : ⟪u₀.toBall.val, w⟫_ℝ = ⟪p₀, w⟫_ℝ := by
        rw [ht₀, inner_add_left, real_inner_smul_left, hvw, mul_zero, add_zero]
      have hw_pos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
      have hlt : |⟪u₀.toBall.val, w⟫_ℝ| < |‖w‖| := (abs_of_nonneg (norm_nonneg w)).symm ▸
        (abs_real_inner_le_norm u₀.toBall.val w).trans_lt
          (by simpa only [one_mul] using mul_lt_mul_of_pos_right u₀.norm_lt_one hw_pos)
      simpa only [huw] using sq_lt_sq.mpr hlt
    set d : ℝ := Real.sqrt (‖w‖ ^ 2 - ⟪p₀, w⟫_ℝ ^ 2)
    have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hc_lt)
    have hn : IsSpacelikeUnit (d⁻¹ * ⟪p₀, w⟫_ℝ, d⁻¹ • w) := by
      rw [isSpacelikeUnit_iff, lorentzForm_apply, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), mul_pow]
      field_simp [hd.ne']; rw [Real.sq_sqrt (sub_pos.mpr hc_lt).le]
    rw [mem_kleinPlaneLines_iff, mem_hyperboloidPlaneLines_iff]
    refine ⟨(d⁻¹ * ⟪p₀, w⟫_ℝ, d⁻¹ • w), hn, Set.ext fun x ↦ ?_⟩
    obtain ⟨u, rfl⟩ := kleinToHyperboloidEquiv.surjective x
    rw [Set.mem_preimage, Equiv.symm_apply_apply, hgeod, hleq, Set.mem_ofPred_eq,
      real_inner_smul_right, mul_right_inj' (inv_ne_zero hd.ne')]
    refine ⟨fun ⟨t, ht⟩ ↦ by rw [ht, inner_add_left, real_inner_smul_left, hvw, mul_zero, add_zero],
      fun huw ↦ ?_⟩
    have hdec := e2_orth_decomp (norm_sq_plane w ▸ hw_sq ▸ hv_pos) (u.toBall.val - p₀)
      (by rw [← hinn, inner_sub_left, huw, sub_self])
    have hw_perp : WithLp.toLp 2 ![-w 1, w 0] = (-1 : ℝ) • v := by ext i; fin_cases i <;> simp [w]
    rw [hw_perp, smul_smul] at hdec; exact ⟨_, eq_add_of_sub_eq' hdec⟩

/-- The Euclidean plane `(euclideanPlaneLines, euclideanPlaneDist, euclideanPlaneAngle)` is a
Euclidean neutral geometry. -/
theorem isEuclideanNeutralGeometry_euclideanPlane :
    IsEuclideanNeutralGeometry euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle :=
  isEuclideanNeutralGeometry_iff.mpr
    ⟨isNeutralGeometry_euclideanPlane, satisfiesPlayfair_euclideanPlane⟩

/-- Negative witness: the Euclidean plane is not a hyperbolic neutral geometry. -/
theorem not_isHyperbolicNeutralGeometry_euclideanPlane :
    ¬ IsHyperbolicNeutralGeometry euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle :=
  fun hH ↦ hH.not_satisfiesPlayfair satisfiesPlayfair_euclideanPlane

/-- The Lorentzian hyperboloid plane is a hyperbolic neutral geometry. -/
theorem isHyperbolicNeutralGeometry_hyperboloidPlane :
    IsHyperbolicNeutralGeometry hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
      hyperboloidPlaneAngle :=
  isHyperbolicNeutralGeometry_iff.mpr
    ⟨isNeutralGeometry_hyperboloidPlane, not_satisfiesPlayfair_hyperboloidPlane⟩

/-- Negative witness: the Lorentzian hyperboloid plane is not a Euclidean neutral geometry. -/
theorem not_isEuclideanNeutralGeometry_hyperboloidPlane :
    ¬ IsEuclideanNeutralGeometry hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
      hyperboloidPlaneAngle :=
  fun hE ↦ not_satisfiesPlayfair_hyperboloidPlane hE.satisfiesPlayfair

/-- The Beltrami–Klein disk `BirkhoffGeometry.kleinPlaneLines` fails Playfair's postulate. -/
theorem not_satisfiesPlayfair_kleinPlane : ¬ SatisfiesPlayfair kleinPlaneLines := by
  intro hplay
  obtain ⟨l, hl, p, hp, m₁, m₂, hne, hp₁, hp₂, hpar₁, hpar₂⟩ :=
    exists_two_disjointParallels_kleinPlane
  exact hne ((satisfiesPlayfair_iff.mp hplay) l hl p hp m₁ m₂ hp₁ hp₂ hpar₁ hpar₂)

/-- The Beltrami–Klein disk `(kleinPlaneLines, kleinPlaneDist, kleinPlaneAngle)` is a hyperbolic
neutral geometry. -/
theorem isHyperbolicNeutralGeometry_kleinPlane :
    IsHyperbolicNeutralGeometry kleinPlaneLines kleinPlaneDist kleinPlaneAngle :=
  isHyperbolicNeutralGeometry_iff.mpr
    ⟨isNeutralGeometry_kleinPlane, not_satisfiesPlayfair_kleinPlane⟩

/-- Negative witness: the Beltrami–Klein disk is not a Euclidean neutral geometry. -/
theorem not_isEuclideanNeutralGeometry_kleinPlane :
    ¬ IsEuclideanNeutralGeometry kleinPlaneLines kleinPlaneDist kleinPlaneAngle :=
  fun hE ↦ not_satisfiesPlayfair_kleinPlane hE.satisfiesPlayfair

/-- Positive witness: the Beltrami–Klein disk satisfies AAA triangle congruence. -/
theorem satisfiesAAACongruence_kleinPlane :
    SatisfiesAAACongruence kleinPlaneLines kleinPlaneDist kleinPlaneAngle :=
  isHyperbolicNeutralGeometry_kleinPlane.satisfiesAAACongruence

/-- **Axiomatic Independence of Playfair's Parallel Postulate**: neutral plane geometry admits both
Euclidean models (`ℝ × ℝ`) and hyperbolic models (`hyperboloid` and `KleinBall`). -/
theorem playfair_independent_of_neutralGeometry :
    (∃ (P : Type) (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ),
      Nontrivial P ∧ IsNeutralGeometry L d ang ∧ SatisfiesPlayfair L) ∧
    (∃ (P : Type) (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ),
      Nontrivial P ∧ IsNeutralGeometry L d ang ∧ ¬ SatisfiesPlayfair L) :=
  ⟨⟨ℝ × ℝ, euclideanPlaneLines, euclideanPlaneDist, euclideanPlaneAngle, inferInstance,
      isNeutralGeometry_euclideanPlane, satisfiesPlayfair_euclideanPlane⟩,
   ⟨KleinBall E₂, kleinPlaneLines, kleinPlaneDist, kleinPlaneAngle, inferInstance,
      isNeutralGeometry_kleinPlane, not_satisfiesPlayfair_kleinPlane⟩⟩
end ConcreteModelsAndIndependence

end BirkhoffGeometry
