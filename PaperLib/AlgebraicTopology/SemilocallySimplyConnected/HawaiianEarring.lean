module

public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.LocallySimplyConnected
public import TauCeti.Topology.Circle.Degree

/-!
# The Hawaiian Earring: Point-Set Geometry, Pinch Retractions, and Local Connectivity

This module constructs the Hawaiian earring $\mathbb{H} = \bigcup_{n \in \mathbb{N}} C_n
\subseteq \mathbb{C}$ formed by circles $C_n$ of center $\frac{1}{n + 1}$ and radius
$\frac{1}{n + 1}$ tangent to the imaginary axis at $0 \in \mathbb{C}$, develops its point-set
compactness and pairwise-tangency geometry, constructs its petal homeomorphisms, fundamental petal
loops, and continuous pinch retractions onto $S^1$, and establishes path-connectedness, local
path-connectedness, and local/semilocal simple connectivity on $\mathbb{H} \setminus \{0\}$.

## Main declarations

* `TauCeti.hawaiianPetalSet`, `TauCeti.hawaiianEarringSet`, `TauCeti.HawaiianEarring`: the $n$-th
  petal circle $C_n \subseteq \mathbb{C}$, the union $\mathbb{H} = \bigcup_{n \in \mathbb{N}} C_n$,
  and the subspace type `HawaiianEarring` pointed at `0 : HawaiianEarring`.
* `TauCeti.HawaiianEarring.petalHomeomorph`, `TauCeti.HawaiianEarring.petalIncl`,
  `TauCeti.HawaiianEarring.petalLoop`, `TauCeti.HawaiianEarring.pinchRetract`,
  `TauCeti.HawaiianEarring.petalSelfRetract`: petal homeomorphisms $\psi_n \colon S^1
  \simeq_{\mathrm{top}} C_n$, inclusions $\iota_n$, fundamental petal loops $\ell_n$, pinch
  retractions $\rho_n \colon C(\mathbb{H}, S^1)$, and self-retractions $p_n = \iota_n \circ \rho_n$.
* `TauCeti.isClosed_biUnion_hawaiianPetalSet`, `TauCeti.isCompact_hawaiianEarringSet`,
  `TauCeti.HawaiianEarring.puncturedPetalHomeomorph`,
  `TauCeti.HawaiianEarring.locallySimplyConnectedOn_compl_zero`,
  `TauCeti.HawaiianEarring.semilocallySimplyConnectedOn_compl_zero`,
  `TauCeti.HawaiianEarring.instPathConnectedSpace`,
  `TauCeti.HawaiianEarring.instLocallyPathConnectedSpace`: compactness, path and local
  path-connectedness, and local/semilocal simple connectivity away from $0$.
-/

public section

noncomputable section

open Filter Function Set Topology unitInterval

namespace TauCeti

/-! ### Part 1: Petal Circles, Point-Set Geometry, and Closedness in $\mathbb{C}$ -/

/-- The $n$-th **petal circle** $C_n = \{z \in \mathbb{C} \mid \lvert z - \frac{1}{n + 1}\rvert
= \frac{1}{n + 1}\}$ of the Hawaiian earring. -/
@[expose] def hawaiianPetalSet (n : ℕ) : Set ℂ :=
  {z : ℂ | ‖z - (1 / ((n : ℂ) + 1))‖ = 1 / ((n : ℝ) + 1)}

/-- Defining formula for `TauCeti.hawaiianPetalSet`. -/
theorem hawaiianPetalSet_def (n : ℕ) :
    hawaiianPetalSet n = {z : ℂ | ‖z - (1 / ((n : ℂ) + 1))‖ = 1 / ((n : ℝ) + 1)} := (rfl)

/-- Membership characterization for the $n$-th petal circle `TauCeti.hawaiianPetalSet n`. -/
@[simp, grind =]
theorem mem_hawaiianPetalSet_iff {n : ℕ} {z : ℂ} :
    z ∈ hawaiianPetalSet n ↔ ‖z - (1 / ((n : ℂ) + 1))‖ = 1 / ((n : ℝ) + 1) := Iff.rfl

/-- Identification of `hawaiianPetalSet n` with `Metric.sphere (1 / (n + 1)) (1 / (n + 1))`. -/
theorem hawaiianPetalSet_eq_sphere (n : ℕ) :
    hawaiianPetalSet n = Metric.sphere (1 / ((n : ℂ) + 1)) (1 / ((n : ℝ) + 1)) := by
  ext z; simp [hawaiianPetalSet, mem_sphere_iff_norm]

/-- Every petal circle $C_n \subseteq \mathbb{C}$ is closed in $\mathbb{C}$. -/
theorem isClosed_hawaiianPetalSet (n : ℕ) : IsClosed (hawaiianPetalSet n) := by
  rw [hawaiianPetalSet_eq_sphere]; exact Metric.isClosed_sphere

private theorem norm_nat_add_one_complex (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg hn.le]

private theorem norm_one_div_nat_add_one (n : ℕ) :
    ‖(1 / ((n : ℂ) + 1) : ℂ)‖ = 1 / ((n : ℝ) + 1) := by
  rw [norm_div, norm_one, norm_nat_add_one_complex]

/-- The origin $0 \in \mathbb{C}$ belongs to every petal circle $C_n$. -/
theorem zero_mem_hawaiianPetalSet (n : ℕ) : (0 : ℂ) ∈ hawaiianPetalSet n := by
  rw [mem_hawaiianPetalSet_iff, zero_sub, norm_neg, norm_one_div_nat_add_one]

/-- The antipodal diameter point $\frac{2}{n + 1} \in \mathbb{C}$ belongs to $C_n$. -/
theorem two_div_mem_hawaiianPetalSet (n : ℕ) :
    (2 / ((n : ℂ) + 1) : ℂ) ∈ hawaiianPetalSet n := by
  rw [mem_hawaiianPetalSet_iff, show (2 / ((n : ℂ) + 1) : ℂ) - 1 / ((n : ℂ) + 1) =
    1 / ((n : ℂ) + 1) by ring, norm_one_div_nat_add_one]

/-- Every point $z \in C_n$ satisfies $\lvert z \rvert \le \frac{2}{n + 1}$. -/
theorem norm_le_of_mem_hawaiianPetalSet {n : ℕ} {z : ℂ} (hz : z ∈ hawaiianPetalSet n) :
    ‖z‖ ≤ 2 / ((n : ℝ) + 1) := by
  calc
    ‖z‖ = ‖(z - 1 / ((n : ℂ) + 1)) + 1 / ((n : ℂ) + 1)‖ := by ring_nf
    _ ≤ ‖z - 1 / ((n : ℂ) + 1)‖ + ‖(1 / ((n : ℂ) + 1) : ℂ)‖ := norm_add_le _ _
    _ = 2 / ((n : ℝ) + 1) := by
      rw [mem_hawaiianPetalSet_iff.mp hz, norm_one_div_nat_add_one]; ring

/-- Cartesian equation of $C_n$: $z \in C_n \iff \mathrm{Re}(z)^2 + \mathrm{Im}(z)^2 =
\frac{2\,\mathrm{Re}(z)}{n + 1}$. -/
theorem mem_hawaiianPetalSet_iff_re_sq_add_im_sq {n : ℕ} {z : ℂ} :
    z ∈ hawaiianPetalSet n ↔ z.re ^ 2 + z.im ^ 2 = 2 * z.re / ((n : ℝ) + 1) := by
  have hc : (1 / ((n : ℂ) + 1)) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [mem_hawaiianPetalSet_iff, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm,
    Complex.normSq_apply, hc]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  constructor <;> intro h <;> linear_combination h

/-- Distinct petal circles $C_m$ and $C_n$ ($m \ne n$) intersect solely at the origin $\{0\}$. -/
theorem hawaiianPetalSet_inter_eq_singleton_zero {m n : ℕ} (hmn : m ≠ n) :
    hawaiianPetalSet m ∩ hawaiianPetalSet n = {0} := by
  ext z; simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hm, hn⟩ ↦ ?_, fun h ↦ h ▸ ⟨zero_mem_hawaiianPetalSet m, zero_mem_hawaiianPetalSet n⟩⟩
  rw [mem_hawaiianPetalSet_iff_re_sq_add_im_sq] at hm hn
  have hmn' : (1 / ((m : ℝ) + 1) : ℝ) ≠ 1 / ((n : ℝ) + 1) := fun heq ↦
    hmn <| Nat.cast_injective (R := ℝ) <| by
      linarith [inv_inj.mp (by simpa [one_div] using heq : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹)]
  have hre0 : z.re = 0 := by
    have h1 : 2 * z.re * (1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)) = 0 :=
      (by ring : 2 * z.re * (1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)) =
        2 * z.re / ((m : ℝ) + 1) - 2 * z.re / ((n : ℝ) + 1)).trans (by linarith)
    exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hmn') |> fun h ↦ by linarith
  rw [hre0] at hm
  exact Complex.ext hre0 (sq_eq_zero_iff.mp (by linear_combination hm))

/-- For every index subset $A \subseteq \mathbb{N}$, the union $\bigcup_{n \in A} C_n$ of the
corresponding petal circles is closed in $\mathbb{C}$. -/
theorem isClosed_biUnion_hawaiianPetalSet (A : Set ℕ) :
    IsClosed (⋃ n ∈ A, hawaiianPetalSet n) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨n₀, hn₀⟩
  · simp
  · rw [← closure_subset_iff_isClosed]
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact mem_biUnion hn₀ (zero_mem_hawaiianPetalSet n₀)
    · have hwpos : 0 < ‖w‖ / 2 := half_pos (norm_pos_iff.mpr hw0)
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (‖w‖ / 2))
      have hNbound : 2 / ((N : ℝ) + 1) < ‖w‖ / 2 := by
        rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hwpos).mp hN; nlinarith
      have hsplit : (⋃ n ∈ A, hawaiianPetalSet n) =
          (⋃ n ∈ A ∩ Set.Iio N, hawaiianPetalSet n) ∪
            (⋃ n ∈ A ∩ Set.Ici N, hawaiianPetalSet n) := by
        ext z; simp only [mem_iUnion, mem_inter_iff, mem_Iio, mem_Ici, mem_union]
        exact ⟨fun ⟨n, hnA, hzn⟩ ↦ (lt_or_ge n N).imp (fun h ↦ ⟨n, ⟨hnA, h⟩, hzn⟩)
          (fun h ↦ ⟨n, ⟨hnA, h⟩, hzn⟩),
          by rintro (⟨n, ⟨hnA, _⟩, hzn⟩ | ⟨n, ⟨hnA, _⟩, hzn⟩) <;> exact ⟨n, hnA, hzn⟩⟩
      rw [hsplit, closure_union] at hw
      rcases hw with hw_lt | hw_ge
      · have hcl : IsClosed (⋃ n ∈ A ∩ Set.Iio N, hawaiianPetalSet n) :=
          ((Set.finite_Iio N).inter_of_right A).isClosed_biUnion fun n _ ↦
            isClosed_hawaiianPetalSet n
        rw [hcl.closure_eq] at hw_lt
        obtain ⟨n, ⟨hnA, _⟩, hwn⟩ := mem_iUnion₂.mp hw_lt
        exact mem_biUnion hnA hwn
      · exfalso
        obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hw_ge (‖w‖ / 2) hwpos
        obtain ⟨n, ⟨_, hnN⟩, hzn⟩ := mem_iUnion₂.mp hz
        have hnN' : N ≤ n := hnN
        have hzn_norm : ‖z‖ < ‖w‖ / 2 := (norm_le_of_mem_hawaiianPetalSet hzn).trans_lt <|
          (by gcongr : 2 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1)).trans_lt hNbound
        have : ‖w‖ ≤ dist w z + ‖z‖ := by rw [dist_eq_norm]; simpa using norm_add_le (w - z) z
        linarith

/-- The underlying subset $\mathbb{H} = \bigcup_{n \in \mathbb{N}} C_n \subseteq \mathbb{C}$ of the
**Hawaiian earring**. -/
@[expose] def hawaiianEarringSet : Set ℂ := ⋃ n : ℕ, hawaiianPetalSet n

/-- Defining formula for `TauCeti.hawaiianEarringSet`. -/
theorem hawaiianEarringSet_def : hawaiianEarringSet = ⋃ n : ℕ, hawaiianPetalSet n := (rfl)

/-- Membership characterization for `TauCeti.hawaiianEarringSet`. -/
@[simp, grind =]
theorem mem_hawaiianEarringSet_iff {z : ℂ} :
    z ∈ hawaiianEarringSet ↔ ∃ n : ℕ, z ∈ hawaiianPetalSet n := mem_iUnion

/-- Every petal circle $C_n$ is contained in $\mathbb{H}$. -/
theorem hawaiianPetalSet_subset_hawaiianEarringSet (n : ℕ) :
    hawaiianPetalSet n ⊆ hawaiianEarringSet := subset_iUnion hawaiianPetalSet n

/-- The Hawaiian earring subset $\mathbb{H} \subseteq \mathbb{C}$ is closed in $\mathbb{C}$. -/
theorem isClosed_hawaiianEarringSet : IsClosed hawaiianEarringSet := by
  simpa [hawaiianEarringSet] using isClosed_biUnion_hawaiianPetalSet Set.univ

/-- The Hawaiian earring subset $\mathbb{H} \subseteq \mathbb{C}$ is bounded in $\mathbb{C}$. -/
theorem isBounded_hawaiianEarringSet : Bornology.IsBounded hawaiianEarringSet := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz ↦ ?_
  obtain ⟨n, hzn⟩ := mem_hawaiianEarringSet_iff.mp hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_of_mem_hawaiianPetalSet hzn).trans <|
    (by have := n.cast_nonneg (α := ℝ); gcongr : 2 / ((n : ℝ) + 1) ≤ 2 / (0 + 1)).trans
      (by norm_num)

/-- The Hawaiian earring subset $\mathbb{H} \subseteq \mathbb{C}$ is compact. -/
theorem isCompact_hawaiianEarringSet : IsCompact hawaiianEarringSet :=
  Metric.isCompact_of_isClosed_isBounded isClosed_hawaiianEarringSet isBounded_hawaiianEarringSet

/-- The **Hawaiian earring** $\mathbb{H} = \bigcup_{n \in \mathbb{N}} C_n \subseteq \mathbb{C}$,
equipped with the subspace topology. -/
abbrev HawaiianEarring : Type := ↥hawaiianEarringSet

namespace HawaiianEarring

/-! ### Part 2: Basepoint, Petal Homeomorphisms, Fundamental Petal Loops, and Pinch Retractions -/

/-- The distinguished origin basepoint $0 \in \mathbb{H}$ at which all petal circles meet. -/
instance instZero : Zero HawaiianEarring :=
  ⟨⟨0, mem_hawaiianEarringSet_iff.mpr ⟨0, zero_mem_hawaiianPetalSet 0⟩⟩⟩

/-- Coercion of the origin basepoint `0 : HawaiianEarring` to $\mathbb{C}$. -/
@[simp, grind =] theorem coe_zero : ((0 : HawaiianEarring) : ℂ) = 0 := (rfl)

/-- A point of `HawaiianEarring` coerces to $0 \in \mathbb{C}$ if and only if it equals `0`. -/
@[simp, grind =]
theorem coe_eq_zero_iff {z : HawaiianEarring} : (z : ℂ) = 0 ↔ z = 0 :=
  ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h, coe_zero]⟩

/-- `HawaiianEarring` is inhabited by its origin basepoint `0`. -/
instance instInhabited : Inhabited HawaiianEarring := ⟨0⟩

/-- `HawaiianEarring` is compact. -/
instance instCompactSpace : CompactSpace HawaiianEarring :=
  isCompact_iff_compactSpace.mp isCompact_hawaiianEarringSet

/-- `HawaiianEarring` is second-countable as a subspace of $\mathbb{C}$. -/
instance instSecondCountableTopology : SecondCountableTopology HawaiianEarring := inferInstance

/-- `HawaiianEarring` is metrizable as a subspace of $\mathbb{C}$. -/
instance instMetrizableSpace : TopologicalSpace.MetrizableSpace HawaiianEarring := inferInstance

/-- `HawaiianEarring` is nonempty. -/
instance instNonempty : Nonempty HawaiianEarring := ⟨0⟩

/-- `HawaiianEarring` is nontrivial, witnessed by $0 \ne 2 \in C_0 \subseteq \mathbb{H}$. -/
instance instNontrivial : Nontrivial HawaiianEarring :=
  ⟨⟨0, ⟨2, mem_hawaiianEarringSet_iff.mpr ⟨0, by simpa using two_div_mem_hawaiianPetalSet 0⟩⟩,
    fun h ↦ by have := congrArg Subtype.val h; norm_num at this⟩⟩

private theorem sub_div_mem_hawaiianPetalSet (n : ℕ) (u : Circle) :
    (1 - (u : ℂ)) / ((n : ℂ) + 1) ∈ hawaiianPetalSet n := by
  have hnc : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
  rw [mem_hawaiianPetalSet_iff, show (1 - (u : ℂ)) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + 1) =
    -(u : ℂ) / ((n : ℂ) + 1) by field_simp; ring, norm_div, norm_neg, Circle.norm_coe,
    norm_nat_add_one_complex]

private theorem one_sub_mul_mem_unitSphere {n : ℕ} {z : ℂ} (hz : z ∈ hawaiianPetalSet n) :
    1 - ((n : ℂ) + 1) * z ∈ Submonoid.unitSphere ℂ := by
  change 1 - ((n : ℂ) + 1) * z ∈ Metric.sphere (0 : ℂ) 1
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnc : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mem_sphere_zero_iff_norm, show 1 - ((n : ℂ) + 1) * z =
    -(((n : ℂ) + 1) * (z - 1 / ((n : ℂ) + 1))) by field_simp; ring,
    norm_neg, norm_mul, norm_nat_add_one_complex, mem_hawaiianPetalSet_iff.mp hz]
  field_simp

/-- The **petal homeomorphism** $\psi_n \colon S^1 \simeq_{\mathrm{top}} C_n$ sending
$u \in S^1$ to $\frac{1 - u}{n + 1} \in C_n$, with inverse $z \mapsto 1 - (n + 1) z$. -/
def petalHomeomorph (n : ℕ) : Circle ≃ₜ hawaiianPetalSet n where
  toFun u := ⟨(1 - (u : ℂ)) / ((n : ℂ) + 1), sub_div_mem_hawaiianPetalSet n u⟩
  invFun z := ⟨1 - ((n : ℂ) + 1) * (z : ℂ), one_sub_mul_mem_unitSphere z.property⟩
  left_inv u := by
    ext; have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
    change (1 : ℂ) - ((n : ℂ) + 1) * ((1 - (u : ℂ)) / ((n : ℂ) + 1)) = (u : ℂ); field_simp; ring
  right_inv z := by
    ext; have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
    change ((1 : ℂ) - (1 - ((n : ℂ) + 1) * (z : ℂ))) / ((n : ℂ) + 1) = (z : ℂ); field_simp; ring
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- Defining formula for `HawaiianEarring.petalHomeomorph` in complex coordinates. -/
@[simp, grind =] theorem coe_petalHomeomorph_apply (n : ℕ) (u : Circle) :
    ((petalHomeomorph n u : hawaiianPetalSet n) : ℂ) = (1 - (u : ℂ)) / ((n : ℂ) + 1) := (rfl)

/-- Inverse formula for `(HawaiianEarring.petalHomeomorph n).symm` in complex coordinates. -/
@[simp, grind =] theorem coe_petalHomeomorph_symm_apply (n : ℕ) (z : hawaiianPetalSet n) :
    (((petalHomeomorph n).symm z : Circle) : ℂ) = 1 - ((n : ℂ) + 1) * (z : ℂ) := (rfl)

/-- The petal homeomorphism sends $1 \in S^1$ to $0 \in \mathbb{C}$. -/
@[grind =] theorem coe_petalHomeomorph_one (n : ℕ) :
    ((petalHomeomorph n 1 : hawaiianPetalSet n) : ℂ) = 0 := by simp [coe_petalHomeomorph_apply]

/-- The petal homeomorphism sends $-1 \in S^1$ to $\frac{2}{n + 1} \in \mathbb{C}$. -/
@[grind =] theorem coe_petalHomeomorph_neg_one (n : ℕ) :
    ((petalHomeomorph n (-1) : hawaiianPetalSet n) : ℂ) = 2 / ((n : ℂ) + 1) := by
  simp [coe_petalHomeomorph_apply]; ring

/-- The inverse petal homeomorphism sends the origin $0 \in C_n$ to $1 \in S^1$. -/
@[simp, grind =] theorem petalHomeomorph_symm_zero (n : ℕ) :
    (petalHomeomorph n).symm ⟨0, zero_mem_hawaiianPetalSet n⟩ = 1 := by
  ext; simp [coe_petalHomeomorph_symm_apply]

/-- The continuous **petal inclusion** $\iota_n \colon S^1 \to \mathbb{H}$ sending $u \in S^1$ to
$\frac{1 - u}{n + 1} \in C_n \subseteq \mathbb{H}$. -/
def petalIncl (n : ℕ) : C(Circle, HawaiianEarring) :=
  (ContinuousMap.inclusion (hawaiianPetalSet_subset_hawaiianEarringSet n)).comp
    ⟨petalHomeomorph n, (petalHomeomorph n).continuous⟩

/-- Defining formula for `HawaiianEarring.petalIncl`. -/
theorem petalIncl_def (n : ℕ) :
    petalIncl n = (ContinuousMap.inclusion (hawaiianPetalSet_subset_hawaiianEarringSet n)).comp
      ⟨petalHomeomorph n, (petalHomeomorph n).continuous⟩ := (rfl)

/-- Evaluation of `HawaiianEarring.petalIncl` in complex coordinates. -/
@[simp, grind =] theorem coe_petalIncl_apply (n : ℕ) (u : Circle) :
    (petalIncl n u : ℂ) = (1 - (u : ℂ)) / ((n : ℂ) + 1) := (rfl)

/-- The petal inclusion sends $1 \in S^1$ to the origin `0 : HawaiianEarring`. -/
@[simp, grind =] theorem petalIncl_one (n : ℕ) : petalIncl n 1 = 0 := by
  ext; simp [coe_petalIncl_apply]

/-- The petal inclusion sends $-1 \in S^1$ to $\frac{2}{n + 1} \in \mathbb{C}$. -/
@[grind =] theorem coe_petalIncl_neg_one (n : ℕ) :
    (petalIncl n (-1) : ℂ) = 2 / ((n : ℂ) + 1) := by simp [coe_petalIncl_apply]; ring

/-- Every image point of `HawaiianEarring.petalIncl n` lies on the $n$-th petal circle $C_n$. -/
theorem petalIncl_mem_hawaiianPetalSet (n : ℕ) (u : Circle) :
    (petalIncl n u : ℂ) ∈ hawaiianPetalSet n := by
  rw [coe_petalIncl_apply]; exact sub_div_mem_hawaiianPetalSet n u

/-- The $n$-th **fundamental petal loop** $\ell_n \colon [0, 1] \to \mathbb{H}$ based at $0$,
given by $\ell_n(t) = \iota_n(e^{2\pi i t}) = \frac{1 - e^{2\pi i t}}{n + 1}$. -/
def petalLoop (n : ℕ) : Path (0 : HawaiianEarring) 0 :=
  (Circle.expLoop.map (petalIncl n).continuous).cast (petalIncl_one n).symm (petalIncl_one n).symm

/-- Defining formula for `HawaiianEarring.petalLoop`. -/
theorem petalLoop_def (n : ℕ) :
    petalLoop n = (Circle.expLoop.map (petalIncl n).continuous).cast
      (petalIncl_one n).symm (petalIncl_one n).symm := (rfl)

/-- Pointwise evaluation of `HawaiianEarring.petalLoop` via `petalIncl` and `Circle.exp`. -/
@[simp, grind =] theorem petalLoop_apply (n : ℕ) (t : I) :
    petalLoop n t = petalIncl n (Circle.exp (2 * Real.pi * t)) := by rw [petalLoop_def]; simp

/-- Pointwise evaluation of `HawaiianEarring.petalLoop` in complex coordinates. -/
@[grind =] theorem coe_petalLoop_apply (n : ℕ) (t : I) :
    (petalLoop n t : ℂ) = (1 - (Circle.exp (2 * Real.pi * t) : ℂ)) / ((n : ℂ) + 1) := by
  rw [petalLoop_apply, coe_petalIncl_apply]

/-- Every point on `HawaiianEarring.petalLoop n` lies on the $n$-th petal circle $C_n$. -/
theorem petalLoop_mem_hawaiianPetalSet (n : ℕ) (t : I) :
    (petalLoop n t : ℂ) ∈ hawaiianPetalSet n := by
  rw [petalLoop_apply]; exact petalIncl_mem_hawaiianPetalSet n _

private def pinchRetractFun (n : ℕ) (z : HawaiianEarring) : Circle := by
  classical exact if hz : (z : ℂ) ∈ hawaiianPetalSet n then
    ⟨1 - ((n : ℂ) + 1) * (z : ℂ), one_sub_mul_mem_unitSphere hz⟩ else 1

private theorem coe_pinchRetractFun_of_mem {n : ℕ} {z : HawaiianEarring}
    (hz : (z : ℂ) ∈ hawaiianPetalSet n) :
    (pinchRetractFun n z : ℂ) = 1 - ((n : ℂ) + 1) * (z : ℂ) := by dsimp [pinchRetractFun]; simp [hz]

private theorem coe_pinchRetractFun_of_notMem {n : ℕ} {z : HawaiianEarring}
    (hz : (z : ℂ) ∉ hawaiianPetalSet n) :
    (pinchRetractFun n z : ℂ) = 1 := by dsimp [pinchRetractFun]; simp [hz]

private theorem continuous_pinchRetractFun (n : ℕ) : Continuous (pinchRetractFun n) := by
  classical
  refine Continuous.subtype_mk ?_ fun z ↦ (pinchRetractFun n z).property
  have hcoe : (fun z : HawaiianEarring ↦ (pinchRetractFun n z : ℂ)) =
      Set.piecewise {z : HawaiianEarring | (z : ℂ) ∈ hawaiianPetalSet n}
        (fun z : HawaiianEarring ↦ 1 - ((n : ℂ) + 1) * (z : ℂ)) (fun _ ↦ 1) := by
    ext z; simp only [Set.piecewise, Set.mem_ofPred_eq]; split_ifs with hz
    · exact coe_pinchRetractFun_of_mem hz
    · exact coe_pinchRetractFun_of_notMem hz
  rw [hcoe]
  let C_sub : Set HawaiianEarring := {z : HawaiianEarring | (z : ℂ) ∈ hawaiianPetalSet n}
  let D_sub : Set HawaiianEarring :=
    {z : HawaiianEarring | (z : ℂ) ∈ ⋃ m ∈ ({n}ᶜ : Set ℕ), hawaiianPetalSet m}
  have hC_closed : IsClosed C_sub := (isClosed_hawaiianPetalSet n).preimage continuous_subtypeVal
  have hD_closed : IsClosed D_sub :=
    (isClosed_biUnion_hawaiianPetalSet ({n}ᶜ)).preimage continuous_subtypeVal
  have hcompl_sub : C_subᶜ ⊆ D_sub := fun z hz ↦ by
    obtain ⟨m, hm⟩ := mem_hawaiianEarringSet_iff.mp z.property
    have hmn : m ≠ n := fun h ↦ hz (by simpa [C_sub, h] using hm)
    exact mem_biUnion hmn hm
  refine continuous_piecewise (fun z hz ↦ ?_) (by fun_prop) continuous_const.continuousOn
  rw [frontier_eq_closure_inter_closure] at hz
  have hzC : z ∈ C_sub := hC_closed.closure_eq ▸ hz.1
  obtain ⟨m, hmn, hzm⟩ := mem_iUnion₂.mp (hD_closed.closure_eq ▸ closure_mono hcompl_sub hz.2)
  have hz0 : (z : ℂ) = 0 := by
    have : (z : ℂ) ∈ hawaiianPetalSet m ∩ hawaiianPetalSet n := ⟨hzm, hzC⟩
    rwa [hawaiianPetalSet_inter_eq_singleton_zero hmn, mem_singleton_iff] at this
  simp [hz0]

/-- The $n$-th **pinch retraction** $\rho_n \colon \mathbb{H} \to S^1$, mapping $z \in C_n$ to
$1 - (n + 1) z \in S^1$ and collapsing every other petal $C_m$ ($m \ne n$) to $1 \in S^1$. -/
def pinchRetract (n : ℕ) : C(HawaiianEarring, Circle) :=
  ⟨pinchRetractFun n, continuous_pinchRetractFun n⟩

/-- Defining formula for `HawaiianEarring.pinchRetract` on $C_n$ and away from $C_n$. -/
theorem coe_pinchRetract_def (n : ℕ) (z : HawaiianEarring) :
    (pinchRetract n z : ℂ) =
      1 - (hawaiianPetalSet n).indicator (fun w : ℂ ↦ ((n : ℂ) + 1) * w) (z : ℂ) := by
  change (pinchRetractFun n z : ℂ) = _
  by_cases hz : (z : ℂ) ∈ hawaiianPetalSet n
  · rw [coe_pinchRetractFun_of_mem hz, Set.indicator_of_mem hz]
  · rw [coe_pinchRetractFun_of_notMem hz, Set.indicator_of_notMem hz, sub_zero]

/-- On the $n$-th petal circle $C_n$, `pinchRetract n` sends $z$ to $1 - (n + 1) z$. -/
theorem coe_pinchRetract_of_mem {n : ℕ} {z : HawaiianEarring} (hz : (z : ℂ) ∈ hawaiianPetalSet n) :
    (pinchRetract n z : ℂ) = 1 - ((n : ℂ) + 1) * (z : ℂ) := coe_pinchRetractFun_of_mem hz

/-- Outside the $n$-th petal circle $C_n$, `pinchRetract n` is constant with value $1 \in S^1$. -/
theorem pinchRetract_of_notMem {n : ℕ} {z : HawaiianEarring} (hz : (z : ℂ) ∉ hawaiianPetalSet n) :
    pinchRetract n z = 1 := Circle.ext (coe_pinchRetractFun_of_notMem hz)

/-- The pinch retraction sends the origin basepoint $0 \in \mathbb{H}$ to $1 \in S^1$. -/
@[simp, grind =] theorem pinchRetract_zero (n : ℕ) : pinchRetract n 0 = 1 := by
  ext; rw [coe_pinchRetract_of_mem (zero_mem_hawaiianPetalSet n)]; simp

/-- For $m \ne n$, `pinchRetract n` collapses every point of the $m$-th petal circle $C_m$ to
$1 \in S^1$. -/
theorem pinchRetract_of_mem_hawaiianPetalSet_ne {m n : ℕ} (hmn : m ≠ n) {z : HawaiianEarring}
    (hz : (z : ℂ) ∈ hawaiianPetalSet m) : pinchRetract n z = 1 := by
  by_cases hzn : (z : ℂ) ∈ hawaiianPetalSet n
  · have hz0 : z = 0 := Subtype.ext <| by
      have : (z : ℂ) ∈ hawaiianPetalSet m ∩ hawaiianPetalSet n := ⟨hz, hzn⟩
      rwa [hawaiianPetalSet_inter_eq_singleton_zero hmn, mem_singleton_iff] at this
    rw [hz0, pinchRetract_zero]
  · exact pinchRetract_of_notMem hzn

/-- Pointwise left-inverse identity $\rho_n(\iota_n(u)) = u$ for the $n$-th pinch retraction. -/
@[simp, grind =] theorem pinchRetract_petalIncl_self (n : ℕ) (u : Circle) :
    pinchRetract n (petalIncl n u) = u := by
  ext; rw [coe_pinchRetract_of_mem (petalIncl_mem_hawaiianPetalSet n u), coe_petalIncl_apply]
  have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
  field_simp; ring

/-- Composition identity $\rho_n \circ \iota_n = \mathrm{id}_{S^1}$ for the $n$-th pinch retraction.
-/
@[simp, grind =] theorem pinchRetract_comp_petalIncl (n : ℕ) :
    (pinchRetract n).comp (petalIncl n) = ContinuousMap.id Circle :=
  ContinuousMap.ext fun u ↦ pinchRetract_petalIncl_self n u

/-- For $m \ne n$, `pinchRetract n` collapses the image of `petalIncl m` to $1 \in S^1$. -/
theorem pinchRetract_petalIncl_of_ne {m n : ℕ} (hmn : m ≠ n) (u : Circle) :
    pinchRetract n (petalIncl m u) = 1 :=
  pinchRetract_of_mem_hawaiianPetalSet_ne hmn (petalIncl_mem_hawaiianPetalSet m u)

/-- Pointwise evaluation of `pinchRetract n` along `petalLoop m` via Kronecker delta. -/
theorem pinchRetract_petalLoop_apply (m n : ℕ) (t : I) :
    pinchRetract n (petalLoop m t) = if m = n then Circle.exp (2 * Real.pi * t) else 1 := by
  rw [petalLoop_apply]; split_ifs with hmn
  · subst hmn; exact pinchRetract_petalIncl_self m _
  · exact pinchRetract_petalIncl_of_ne hmn _

/-- Pointwise evaluation of `pinchRetract n` along the matching petal loop `petalLoop n`. -/
@[grind =] theorem pinchRetract_petalLoop_self (n : ℕ) (t : I) :
    pinchRetract n (petalLoop n t) = Circle.exp (2 * Real.pi * t) := by
  rw [petalLoop_apply, pinchRetract_petalIncl_self]

/-- Pointwise evaluation of `pinchRetract n` along a distinct petal loop `petalLoop m` ($m \ne n$).
-/
theorem pinchRetract_petalLoop_of_ne {m n : ℕ} (hmn : m ≠ n) (t : I) :
    pinchRetract n (petalLoop m t) = 1 := by
  rw [petalLoop_apply]; exact pinchRetract_petalIncl_of_ne hmn _

/-- Pushing `petalLoop n` forward along `pinchRetract n` recovers `Circle.expLoop`. -/
theorem map_pinchRetract_petalLoop_self (n : ℕ) :
    ((petalLoop n).map (pinchRetract n).continuous).cast
      (pinchRetract_zero n).symm (pinchRetract_zero n).symm = Circle.expLoop := by ext t; simp

/-- Pushing `petalLoop m` ($m \ne n$) forward along `pinchRetract n` yields `Path.refl 1`. -/
theorem map_pinchRetract_petalLoop_of_ne {m n : ℕ} (hmn : m ≠ n) :
    ((petalLoop m).map (pinchRetract n).continuous).cast
      (pinchRetract_zero n).symm (pinchRetract_zero n).symm = Path.refl 1 :=
  Path.ext (funext fun t ↦ pinchRetract_petalLoop_of_ne hmn t)

/-- The $n$-th **petal self-retraction** $p_n = \iota_n \circ \rho_n \colon \mathbb{H} \to
\mathbb{H}$, retracting $\mathbb{H}$ onto $C_n$ while collapsing $\bigcup_{m \ne n} C_m$ to $0$. -/
def petalSelfRetract (n : ℕ) : C(HawaiianEarring, HawaiianEarring) :=
  (petalIncl n).comp (pinchRetract n)

/-- Defining formula for `HawaiianEarring.petalSelfRetract`. -/
theorem petalSelfRetract_def (n : ℕ) :
    petalSelfRetract n = (petalIncl n).comp (pinchRetract n) := (rfl)

/-- Pointwise evaluation of `HawaiianEarring.petalSelfRetract`. -/
@[simp, grind =] theorem petalSelfRetract_apply (n : ℕ) (z : HawaiianEarring) :
    petalSelfRetract n z = petalIncl n (pinchRetract n z) := (rfl)

/-- The petal self-retraction fixes the origin basepoint $0 \in \mathbb{H}$. -/
@[grind =] theorem petalSelfRetract_zero (n : ℕ) : petalSelfRetract n 0 = 0 := by simp

/-- The $n$-th petal self-retraction fixes every point of the $n$-th petal `petalIncl n u`. -/
@[grind =] theorem petalSelfRetract_petalIncl_self (n : ℕ) (u : Circle) :
    petalSelfRetract n (petalIncl n u) = petalIncl n u := by simp

/-- Idempotence of the $n$-th petal self-retraction. -/
@[grind =] theorem petalSelfRetract_idem (n : ℕ) (z : HawaiianEarring) :
    petalSelfRetract n (petalSelfRetract n z) = petalSelfRetract n z := by simp

/-- For $m \ne n$, `petalSelfRetract n` collapses every point of the $m$-th petal circle $C_m$ to
$0 \in \mathbb{H}$. -/
theorem petalSelfRetract_of_mem_hawaiianPetalSet_ne {m n : ℕ} (hmn : m ≠ n)
    {z : HawaiianEarring} (hz : (z : ℂ) ∈ hawaiianPetalSet m) :
    petalSelfRetract n z = 0 := by simp [pinchRetract_of_mem_hawaiianPetalSet_ne hmn hz]

/-! ### Part 3: Path-Connectedness, Local Path-Connectedness, and Punctured Petals -/

private theorem petalIncl_symm_eq (n : ℕ) {z : HawaiianEarring}
    (hzn : (z : ℂ) ∈ hawaiianPetalSet n) :
    petalIncl n ((petalHomeomorph n).symm ⟨(z : ℂ), hzn⟩) = z := by
  ext; rw [coe_petalIncl_apply, ← coe_petalHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- `HawaiianEarring` is path-connected: every point lies on some petal $C_n = \iota_n(S^1)$ and is
joined to $0 = \iota_n(1)$ along that petal. -/
instance instPathConnectedSpace : PathConnectedSpace HawaiianEarring := by
  refine PathConnectedSpace.mk ⟨0⟩ fun x y ↦ ?_
  have hjoin (z : HawaiianEarring) : Joined (0 : HawaiianEarring) z := by
    obtain ⟨n, hzn⟩ := mem_hawaiianEarringSet_iff.mp z.property
    obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : Circle) ((petalHomeomorph n).symm ⟨(z : ℂ), hzn⟩)
    exact ⟨(γ.map (petalIncl n).continuous).cast (petalIncl_one n).symm
      (petalIncl_symm_eq n hzn).symm⟩
  exact (hjoin x).symm.trans (hjoin y)

/-- The punctured $n$-th petal $C_n \setminus \{0\}$ inside `HawaiianEarring`. -/
@[expose] def puncturedPetal (n : ℕ) : Set HawaiianEarring :=
  {z : HawaiianEarring | (z : ℂ) ∈ hawaiianPetalSet n ∧ z ≠ 0}

/-- Defining formula for `HawaiianEarring.puncturedPetal`. -/
theorem puncturedPetal_def (n : ℕ) :
    puncturedPetal n = {z : HawaiianEarring | (z : ℂ) ∈ hawaiianPetalSet n ∧ z ≠ 0} := (rfl)

/-- Membership characterization for `HawaiianEarring.puncturedPetal`. -/
@[simp, grind =] theorem mem_puncturedPetal_iff {n : ℕ} {z : HawaiianEarring} :
    z ∈ puncturedPetal n ↔ (z : ℂ) ∈ hawaiianPetalSet n ∧ z ≠ 0 := Iff.rfl

/-- The punctured $n$-th petal $C_n \setminus \{0\}$ equals the complement in $\mathbb{H}$ of the
closed union $\bigcup_{m \ne n} C_m$. -/
theorem puncturedPetal_eq_compl_otherPetals (n : ℕ) :
    puncturedPetal n =
      {z : HawaiianEarring | (z : ℂ) ∈ ⋃ m ∈ ({n}ᶜ : Set ℕ), hawaiianPetalSet m}ᶜ := by
  ext z
  simp only [mem_puncturedPetal_iff, mem_compl_iff, Set.mem_ofPred_eq, mem_iUnion, not_exists]
  refine ⟨fun ⟨hzn, hz0⟩ m hmn hzm ↦ hz0 <| Subtype.ext <| ?_, fun hnot ↦ ?_⟩
  · have : (z : ℂ) ∈ hawaiianPetalSet m ∩ hawaiianPetalSet n := ⟨hzm, hzn⟩
    rwa [hawaiianPetalSet_inter_eq_singleton_zero hmn, mem_singleton_iff] at this
  · obtain ⟨m, hzm⟩ := mem_hawaiianEarringSet_iff.mp z.property
    rcases eq_or_ne m n with hmn | hmn
    · subst hmn; exact ⟨hzm, fun hz0 ↦ hnot (m + 1) (Nat.succ_ne_self m)
        (by simpa [hz0] using zero_mem_hawaiianPetalSet (m + 1))⟩
    · exact False.elim (hnot m hmn hzm)

/-- Every punctured petal $C_n \setminus \{0\}$ is open in `HawaiianEarring`. -/
theorem isOpen_puncturedPetal (n : ℕ) : IsOpen (puncturedPetal n) := by
  rw [puncturedPetal_eq_compl_otherPetals]
  exact ((isClosed_biUnion_hawaiianPetalSet ({n}ᶜ)).preimage continuous_subtypeVal).isOpen_compl

/-- The complement $\mathbb{H} \setminus \{0\}$ of the origin is $\bigcup_n (C_n \setminus \{0\})$.
-/
theorem iUnion_puncturedPetal_eq_compl_zero :
    (⋃ n : ℕ, puncturedPetal n) = ({0}ᶜ : Set HawaiianEarring) := by
  ext z; simp only [mem_iUnion, mem_puncturedPetal_iff, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hz0⟩ ↦ hz0, fun hz0 ↦
    let ⟨n, hzn⟩ := mem_hawaiianEarringSet_iff.mp z.property; ⟨n, hzn, hz0⟩⟩

/-- Homeomorphism between $S^1 \setminus \{1\}$ and the punctured $n$-th petal
$C_n \setminus \{0\} \subseteq \mathbb{H}$, induced by $\psi_n$. -/
def puncturedPetalHomeomorph (n : ℕ) :
    ({(1 : Circle)}ᶜ : Set Circle) ≃ₜ puncturedPetal n where
  toFun u := ⟨petalIncl n u.val, petalIncl_mem_hawaiianPetalSet n u.val, fun h0 ↦ u.property <| by
    simpa using congrArg (pinchRetract n) h0⟩
  invFun z := ⟨(petalHomeomorph n).symm ⟨(z.val : ℂ), z.property.1⟩, fun h1 ↦ z.property.2 <| by
    rw [← petalIncl_symm_eq n z.property.1, h1, petalIncl_one]⟩
  left_inv u := Subtype.ext <| Circle.ext <| by
    rw [coe_petalHomeomorph_symm_apply, coe_petalIncl_apply]
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
    field_simp; ring
  right_inv z := Subtype.ext (petalIncl_symm_eq n z.property.1)
  continuous_toFun := ((petalIncl n).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((petalHomeomorph n).symm.continuous.comp
      (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _)).subtype_mk _

/-- Evaluation of `HawaiianEarring.puncturedPetalHomeomorph` in complex coordinates. -/
@[simp, grind =]
theorem coe_puncturedPetalHomeomorph_apply (n : ℕ) (u : ({(1 : Circle)}ᶜ : Set Circle)) :
    ((puncturedPetalHomeomorph n u : HawaiianEarring) : ℂ) = (1 - (u : ℂ)) / ((n : ℂ) + 1) :=
  coe_petalIncl_apply n u.val

/-- Evaluation of `(HawaiianEarring.puncturedPetalHomeomorph n).symm` in complex coordinates. -/
@[simp, grind =]
theorem coe_puncturedPetalHomeomorph_symm_apply (n : ℕ) (z : puncturedPetal n) :
    (((puncturedPetalHomeomorph n).symm z : Circle) : ℂ) = 1 - ((n : ℂ) + 1) * (z.val : ℂ) :=
  coe_petalHomeomorph_symm_apply n _

/-- Every punctured petal $C_n \setminus \{0\}$ is locally simply connected in the subspace
topology. -/
instance instLocallySimplyConnectedSpacePuncturedPetal (n : ℕ) :
    TauCeti.LocallySimplyConnectedSpace (puncturedPetal n) := by
  have : TauCeti.LocallySimplyConnectedSpace ({(1 : Circle)}ᶜ : Set Circle) :=
    isClosed_singleton.isOpen_compl.locallySimplyConnectedSpace
  exact (puncturedPetalHomeomorph n).locallySimplyConnectedSpace_iff.mp inferInstance

/-- `HawaiianEarring` is locally simply connected on $\mathbb{H} \setminus \{0\}$. -/
theorem locallySimplyConnectedOn_compl_zero :
    LocallySimplyConnectedOn ({0}ᶜ : Set HawaiianEarring) := by
  rw [← iUnion_puncturedPetal_eq_compl_zero, locallySimplyConnectedOn_iUnion]
  exact fun n ↦ (isOpen_puncturedPetal n).locallySimplyConnectedOn

/-- `HawaiianEarring` is semilocally simply connected on $\mathbb{H} \setminus \{0\}$. -/
theorem semilocallySimplyConnectedOn_compl_zero :
    SemilocallySimplyConnectedOn ({0}ᶜ : Set HawaiianEarring) :=
  locallySimplyConnectedOn_compl_zero.semilocallySimplyConnectedOn

private theorem isPathConnected_circle_arc {δ : ℝ} (hδ : 0 < δ) :
    IsPathConnected {u : Circle | ‖1 - (u : ℂ)‖ < δ} := by
  refine ⟨1, by simpa using hδ, fun u hu ↦ ?_⟩
  have hnorm_exp (θ : ℝ) : ‖1 - (Circle.exp θ : ℂ)‖ = √(2 * (1 - Real.cos θ)) := by
    rw [Circle.coe_exp, Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    congr 1; linarith [Real.cos_sq_add_sin_sq θ]
  let θ : ℝ := Complex.arg (u : ℂ)
  refine ⟨⟨⟨fun s ↦ Circle.exp ((s : ℝ) * θ), by fun_prop⟩, by simp, by simp [θ]⟩, fun s ↦ ?_⟩
  change ‖1 - (Circle.exp ((s : ℝ) * θ) : ℂ)‖ < δ
  have hcos : Real.cos θ ≤ Real.cos ((s : ℝ) * θ) := by
    rw [← Real.cos_abs θ, ← Real.cos_abs ((s : ℝ) * θ), abs_mul, abs_of_nonneg s.property.1]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg s.property.1 (abs_nonneg θ))
      (Complex.abs_arg_le_pi (u : ℂ)) (mul_le_of_le_one_left (abs_nonneg θ) s.property.2)
  have hle : ‖1 - (Circle.exp ((s : ℝ) * θ) : ℂ)‖ ≤ ‖1 - (u : ℂ)‖ := by
    conv_rhs => rw [(Circle.exp_arg u).symm]
    rw [hnorm_exp, hnorm_exp]; exact Real.sqrt_le_sqrt (by linarith)
  exact hle.trans_lt hu

private theorem isPathConnected_ball_zero {ε : ℝ} (hε : 0 < ε) :
    IsPathConnected (Metric.ball (0 : HawaiianEarring) ε) := by
  refine ⟨0, Metric.mem_ball_self hε, fun z hz ↦ ?_⟩
  have hz_norm : ‖(z : ℂ)‖ < ε := by simpa [Subtype.dist_eq, dist_zero_right] using hz
  obtain ⟨n, hzn⟩ := mem_hawaiianEarringSet_iff.mp z.property
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let u : Circle := (petalHomeomorph n).symm ⟨(z : ℂ), hzn⟩
  have hu_arc : u ∈ {v : Circle | ‖1 - (v : ℂ)‖ < ((n : ℝ) + 1) * ε} := by
    rw [Set.mem_ofPred_eq, coe_petalHomeomorph_symm_apply,
      show (1 : ℂ) - (1 - ((n : ℂ) + 1) * (z : ℂ)) = ((n : ℂ) + 1) * (z : ℂ) by ring,
      norm_mul, norm_nat_add_one_complex]
    exact mul_lt_mul_of_pos_left hz_norm hn_pos
  obtain ⟨γ, hγ⟩ := (isPathConnected_circle_arc (mul_pos hn_pos hε)).joinedIn 1
    (by simpa using mul_pos hn_pos hε) u hu_arc
  refine ⟨(γ.map (petalIncl n).continuous).cast (petalIncl_one n).symm
    (petalIncl_symm_eq n hzn).symm, fun s ↦ ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Path.cast_coe, Path.map_coe, Function.comp_apply,
    coe_zero, dist_zero_right, coe_petalIncl_apply, norm_div, norm_nat_add_one_complex,
    div_lt_iff₀ hn_pos, mul_comm]
  exact hγ s

/-- `HawaiianEarring` is locally path-connected: away from $0$ it is locally simply connected, and
at $0$ every metric ball $\mathbb{H} \cap B_{\mathbb{C}}(0, \varepsilon)$ is path-connected. -/
instance instLocallyPathConnectedSpace : LocallyPathConnectedSpace HawaiianEarring where
  path_connected_basis z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Metric.nhds_basis_ball.to_hasBasis'
        (fun ε hε ↦ ⟨Metric.ball 0 ε,
          ⟨Metric.ball_mem_nhds 0 hε, isPathConnected_ball_zero hε⟩, Subset.rfl⟩)
        (fun _ hU ↦ hU.1)
    · exact (locallySimplyConnectedOn_compl_zero.at hz0).hasBasis_isPathConnected

end HawaiianEarring

end TauCeti

end
