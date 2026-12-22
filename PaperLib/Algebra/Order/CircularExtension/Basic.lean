module

public import PaperLib.Algebra.Order.LeftOrderable
public import PaperLib.Dynamics.Circle.OrderCocycle

import Mathlib.Order.Int.LeastGreatest

/-!
# Cofinal Elements, Inhomogeneous Circular Orderings, and Central Extensions

Cofinal subsets and elements in left-ordered groups, unique floor coefficients with respect to a
positive cofinal element, the root-generation cofinality criterion, inhomogeneous circular order
$2$-cocycles and their bijection with left-invariant homogeneous circular orders, the left-ordered
central extension of a circularly ordered group, and the lift--quotient correspondence.

## Main declarations

- `Group.IsCofinalSet`, `Group.IsCofinal`, `Group.isCofinal_iff_exists_zpow_lt_and_lt`,
  `Group.isCofinal_iff_exists_zpow_le_lt`, `Group.isCofinal_zpow_iff`,
  `Group.existsUnique_zpow_le_lt`, `Group.cofinalFloor`, `Group.cofinalFloor_inv`,
  `Group.cofinalFloor_mul_bounds`, `Group.cofinalFloor_pow_bounds`,
  `Group.cofinalFloor_pow_superadditive`, `Group.isCofinal_of_closure_eq_top_of_zpow_eq`,
  `Group.not_isCofinal_one_punit`.
- `Order.Circular.IsInhomCircularOrder`, `Order.Circular.IsCircularlyOrderable`,
  `Order.Circular.toHomCircularOrder`, `Order.Circular.ofHomCircularOrder`,
  `Order.Circular.inhomEquivLeftInvariantCircularOrder`, `Order.Circular.reverseInhom`,
  `Order.Circular.IsInhomCircularOrder.reverse`,
  `Order.Circular.IsCircularlyOrderable.of_injective`, `MulEquiv.isCircularlyOrderable_iff`.
- `Order.Circular.CircularExtension`, `Order.Circular.CircularExtension.centralGen`,
  `Order.Circular.CircularExtension.isCofinal_centralGen`,
  `Order.Circular.CircularExtension.cofinalFloor_centralGen`,
  `Order.Circular.CircularExtension.inl`, `Order.Circular.CircularExtension.proj`,
  `Order.Circular.CircularExtension.ker_proj`.
- `Order.Circular.normal_zpowers_of_mem_center`, `Order.Circular.fundamentalRep`,
  `Order.Circular.quotientCircularOrder`,
  `Order.Circular.isInhomCircularOrder_quotientCircularOrder`,
  `Order.Circular.equivCircularExtensionQuotientMul`,
  `Order.Circular.equivCircularExtensionQuotientOrder`,
  `Order.Circular.CircularExtension.quotientEquiv`,
  `Order.Circular.CircularExtension.quotientCircularOrder_centralGen`,
  `Group.IsLeftOrderable.isCircularlyOrderable`.
- `Order.Circular.unitsIntCircularOrder`, `Order.Circular.isCircularlyOrderable_units_int`,
  `Order.Circular.not_isInhomCircularOrder_zero_units_int`,
  `Order.Circular.unitsIntCircularExtensionEquivMul`,
  `Order.Circular.punitCircularExtensionEquivMul`.

## References

* Adam Clay, Tyrone Ghaswala, *Cofinal elements and fractional Dehn twist coefficients*,
  arXiv:2210.07044 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma mul_zpow_of_mem_center {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) (k : ℤ) (x : G) : x * z ^ k = z ^ k * x :=
  Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center G) hz k) x

/-! ### Cofinal sets, cofinal elements, and floor coefficients in left-ordered groups -/

namespace Group
section Cofinal

/-- A subset `S` of a linearly ordered type `G` is **cofinal** (two-sided unbounded) if every
element of `G` is strictly bounded both below and above by elements of `S`. -/
def IsCofinalSet {G : Type*} [LinearOrder G] (S : Set G) : Prop :=
  ∀ g : G, ∃ s ∈ S, ∃ t ∈ S, s < g ∧ g < t

/-- Definitional unfolding of `Group.IsCofinalSet`. -/
theorem isCofinalSet_def {G : Type*} [LinearOrder G] (S : Set G) :
    IsCofinalSet S = ∀ g : G, ∃ s ∈ S, ∃ t ∈ S, s < g ∧ g < t := rfl

@[simp, grind =] theorem isCofinalSet_iff {G : Type*} [LinearOrder G] {S : Set G} :
    IsCofinalSet S ↔ ∀ g : G, ∃ s ∈ S, ∃ t ∈ S, s < g ∧ g < t := Iff.rfl

/-- An element `z` of a linearly ordered group `G` is **cofinal** if `⟨z⟩` is two-sided cofinal. -/
def IsCofinal {G : Type*} [Group G] [LinearOrder G] (z : G) : Prop :=
  IsCofinalSet (Subgroup.zpowers z : Set G)

/-- Definitional unfolding of `Group.IsCofinal`. -/
theorem isCofinal_def {G : Type*} [Group G] [LinearOrder G] (z : G) :
    IsCofinal z = IsCofinalSet (Subgroup.zpowers z : Set G) := rfl

/-- Characterization of `Group.IsCofinal` via `Group.IsCofinalSet`. -/
theorem isCofinal_iff {G : Type*} [Group G] [LinearOrder G] {z : G} :
    IsCofinal z ↔ IsCofinalSet (Subgroup.zpowers z : Set G) := Iff.rfl

/-- A cofinal element of a linearly ordered group is never equal to `1`. -/
theorem IsCofinal.ne_one {G : Type*} [Group G] [LinearOrder G] {z : G} (hz : IsCofinal z) :
    z ≠ 1 := by rintro rfl; obtain ⟨_, ⟨k, rfl⟩, _, _, hlt, _⟩ := hz 1; simp at hlt

/-- Cofinality is invariant under taking inverses. -/
@[simp, grind =] theorem isCofinal_inv_iff {G : Type*} [Group G] [LinearOrder G] {z : G} :
    IsCofinal z⁻¹ ↔ IsCofinal z := by simp only [isCofinal_iff, Subgroup.zpowers_inv]

/-- The inverse of a cofinal element is cofinal. -/
theorem IsCofinal.inv {G : Type*} [Group G] [LinearOrder G] {z : G} (hz : IsCofinal z) :
    IsCofinal z⁻¹ := isCofinal_inv_iff.mpr hz

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]

/-- A positive element `1 < z` of a left-ordered group is cofinal iff every `g : G` satisfies
`z ^ (-k) < g < z ^ k` for some `k : ℤ`. -/
theorem isCofinal_iff_exists_zpow_lt_and_lt {z : G} (hz : 1 < z) :
    IsCofinal z ↔ ∀ g : G, ∃ k : ℤ, z ^ (-k) < g ∧ g < z ^ k := by
  refine ⟨fun hzc g ↦ ?_, fun h g ↦ let ⟨k, hlt, hgt⟩ := h g
    ⟨z ^ (-k), ⟨-k, rfl⟩, z ^ k, ⟨k, rfl⟩, hlt, hgt⟩⟩
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hlt, hgt⟩ := hzc g
  exact ⟨max (-a) b, ((zpow_le_zpow_iff_right_of_one_lt hz).mpr (by omega)).trans_lt hlt,
    hgt.trans_le ((zpow_le_zpow_iff_right_of_one_lt hz).mpr (le_max_right _ _))⟩

/-- For any nonzero integer `n`, `z ^ n` is cofinal if and only if `z` is cofinal. -/
theorem isCofinal_zpow_iff {z : G} {n : ℤ} (hn : n ≠ 0) : IsCofinal (z ^ n) ↔ IsCofinal z := by
  refine ⟨fun h g ↦ ?_, fun hzc ↦ ?_⟩
  · obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hlt, hgt⟩ := h g
    dsimp only at hlt hgt; rw [← zpow_mul] at hlt hgt
    exact ⟨z ^ (n * a), ⟨n * a, rfl⟩, z ^ (n * b), ⟨n * b, rfl⟩, hlt, hgt⟩
  · have hpos : ∀ {w : G} {m : ℤ}, 1 < w → IsCofinal w → 0 < m → IsCofinal (w ^ m) :=
      fun hw hwc hm ↦ (isCofinal_iff_exists_zpow_lt_and_lt
        (by simpa only [zpow_zero] using (zpow_lt_zpow_iff_right_of_one_lt hw).mpr hm)).mpr
        fun g ↦ by
          obtain ⟨k, hlt, hgt⟩ := (isCofinal_iff_exists_zpow_lt_and_lt hw).mp hwc g
          have hk : 0 < k := by
            have := (zpow_lt_zpow_iff_right_of_one_lt hw).mp (hlt.trans hgt); omega
          refine ⟨k, ?_, ?_⟩ <;> rw [← zpow_mul]
          · exact ((zpow_le_zpow_iff_right_of_one_lt hw).mpr (by nlinarith)).trans_lt hlt
          · exact hgt.trans_le ((zpow_le_zpow_iff_right_of_one_lt hw).mpr (by nlinarith))
    rcases lt_or_gt_of_ne hzc.ne_one with hlt | hgt <;> rcases lt_or_gt_of_ne hn with hnlt | hngt
    · simpa only [inv_zpow, zpow_neg, inv_inv] using
        hpos (Left.one_lt_inv_iff.mpr hlt) hzc.inv (neg_pos.mpr hnlt)
    · rw [← isCofinal_inv_iff, ← zpow_neg]; simpa only [inv_zpow, zpow_neg, inv_inv] using
        hpos (Left.one_lt_inv_iff.mpr hlt) hzc.inv hngt
    · rw [← isCofinal_inv_iff, ← zpow_neg]; exact hpos hgt hzc (neg_pos.mpr hnlt)
    · exact hpos hgt hzc hngt

/-- Any nonzero integer power of a cofinal element is cofinal. -/
theorem IsCofinal.zpow_of_ne_zero {z : G} (hz : IsCofinal z) {n : ℤ} (hn : n ≠ 0) :
    IsCofinal (z ^ n) := (isCofinal_zpow_iff hn).mpr hz

/-- For a positive cofinal element `z` of a left-ordered group, every element `h : G` lies in a
unique half-open interval `[z ^ k, z ^ (k + 1))`. -/
theorem existsUnique_zpow_le_lt {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) (h : G) :
    ∃! k : ℤ, z ^ k ≤ h ∧ h < z ^ (k + 1) := by
  obtain ⟨m, hlt, hgt⟩ := (isCofinal_iff_exists_zpow_lt_and_lt hz1).mp hzc h
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n : ℤ ↦ z ^ n ≤ h)
    ⟨m, fun n hn ↦ ((zpow_lt_zpow_iff_right_of_one_lt hz1).mp (hn.trans_lt hgt)).le⟩ ⟨-m, hlt.le⟩
  have hlt1 : h < z ^ (k + 1) := not_le.mp fun hge ↦ by linarith [hmax (k + 1) hge]
  refine ⟨k, ⟨hk, hlt1⟩, fun l ⟨hl1, hl2⟩ ↦ ?_⟩
  have := (zpow_lt_zpow_iff_right_of_one_lt hz1).mp (hl1.trans_lt hlt1)
  have := (zpow_lt_zpow_iff_right_of_one_lt hz1).mp (hk.trans_lt hl2); omega

/-- A positive element `1 < z` of a left-ordered group is cofinal iff every `g : G` lies in
`[z ^ k, z ^ (k + 1))` for some `k : ℤ`. -/
theorem isCofinal_iff_exists_zpow_le_lt {z : G} (hz1 : 1 < z) :
    IsCofinal z ↔ ∀ g : G, ∃ k : ℤ, z ^ k ≤ g ∧ g < z ^ (k + 1) :=
  ⟨fun hzc g ↦ (existsUnique_zpow_le_lt hz1 hzc g).exists, fun h g ↦
    let ⟨k, hk1, hk2⟩ := h g
    ⟨z ^ (k - 1), ⟨k - 1, rfl⟩, z ^ (k + 1), ⟨k + 1, rfl⟩,
      ((zpow_lt_zpow_iff_right_of_one_lt hz1).mpr (by omega)).trans_le hk1, hk2⟩⟩

/-- The unique floor coefficient `k : ℤ` satisfying `z ^ k ≤ h < z ^ (k + 1)` when `1 < z` is
cofinal in `G`, totalized to `0` otherwise. -/
noncomputable def cofinalFloor (z h : G) : ℤ :=
  have := Classical.propDecidable
  if hcond : 1 < z ∧ IsCofinal z then
    Classical.choose (existsUnique_zpow_le_lt hcond.1 hcond.2 h).exists
  else 0

/-- Definitional unfolding of `Group.cofinalFloor`. -/
theorem cofinalFloor_def (z h : G) :
    cofinalFloor z h =
      (have := Classical.propDecidable
      if hcond : 1 < z ∧ IsCofinal z then
        Classical.choose (existsUnique_zpow_le_lt hcond.1 hcond.2 h).exists
      else 0) := rfl

private lemma cofinalFloor_spec {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) (h : G) :
    z ^ cofinalFloor z h ≤ h ∧ h < z ^ (cofinalFloor z h + 1) := by
  classical
  have hcond : 1 < z ∧ IsCofinal z := ⟨hz1, hzc⟩
  simp only [cofinalFloor_def, hcond]
  exact Classical.choose_spec (existsUnique_zpow_le_lt hz1 hzc h).exists

/-- Lower bound `z ^ cofinalFloor z h ≤ h` for a positive cofinal element `z`. -/
theorem zpow_cofinalFloor_le {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) (h : G) :
    z ^ cofinalFloor z h ≤ h := (cofinalFloor_spec hz1 hzc h).1

/-- Strict upper bound `h < z ^ (cofinalFloor z h + 1)` for a positive cofinal element `z`. -/
theorem lt_zpow_cofinalFloor_add_one {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) (h : G) :
    h < z ^ (cofinalFloor z h + 1) := (cofinalFloor_spec hz1 hzc h).2

/-- Characterization of `k = cofinalFloor z h` by `z ^ k ≤ h ∧ h < z ^ (k + 1)`. -/
theorem eq_cofinalFloor_iff {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) {h : G} {k : ℤ} :
    k = cofinalFloor z h ↔ z ^ k ≤ h ∧ h < z ^ (k + 1) :=
  ⟨by rintro rfl; exact cofinalFloor_spec hz1 hzc h,
    fun hk ↦ (existsUnique_zpow_le_lt hz1 hzc h).unique hk (cofinalFloor_spec hz1 hzc h)⟩

/-- Symmetric characterization of `cofinalFloor z h = k`. -/
theorem cofinalFloor_eq_iff {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) {h : G} {k : ℤ} :
    cofinalFloor z h = k ↔ z ^ k ≤ h ∧ h < z ^ (k + 1) :=
  eq_comm.trans (eq_cofinalFloor_iff hz1 hzc)

@[simp, grind =] theorem cofinalFloor_one {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) :
    cofinalFloor z 1 = 0 := (cofinalFloor_eq_iff hz1 hzc).mpr ⟨by simp, by simpa using hz1⟩

@[simp, grind =] theorem cofinalFloor_zpow {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) (k : ℤ) :
    cofinalFloor z (z ^ k) = k :=
  (cofinalFloor_eq_iff hz1 hzc).mpr ⟨le_rfl, (zpow_lt_zpow_iff_right_of_one_lt hz1).mpr (by omega)⟩

@[simp, grind =] theorem cofinalFloor_self {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) :
    cofinalFloor z z = 1 := by simpa using cofinalFloor_zpow hz1 hzc 1

/-- Monotonicity of `cofinalFloor z`. -/
theorem cofinalFloor_mono {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) {g h : G} (hgh : g ≤ h) :
    cofinalFloor z g ≤ cofinalFloor z h := by
  have := (zpow_lt_zpow_iff_right_of_one_lt hz1).mp ((zpow_cofinalFloor_le hz1 hzc g).trans_lt
    (hgh.trans_lt (lt_zpow_cofinalFloor_add_one hz1 hzc h))); omega

/-- Left equivariance of `cofinalFloor z` under powers of `z`. -/
theorem cofinalFloor_zpow_mul {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) (k : ℤ) (h : G) :
    cofinalFloor z (z ^ k * h) = k + cofinalFloor z h :=
  (cofinalFloor_eq_iff hz1 hzc).mpr
    ⟨by rw [zpow_add]; exact (mul_le_mul_iff_left _).mpr (zpow_cofinalFloor_le hz1 hzc h),
      by rw [add_assoc, zpow_add]
         exact (mul_lt_mul_iff_left _).mpr (lt_zpow_cofinalFloor_add_one hz1 hzc h)⟩

/-- Right equivariance of `cofinalFloor z` under powers of a central positive cofinal `z`. -/
theorem cofinalFloor_mul_zpow {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (h : G) (k : ℤ) : cofinalFloor z (h * z ^ k) = cofinalFloor z h + k := by
  rw [mul_zpow_of_mem_center hz, cofinalFloor_zpow_mul hz1 hzc, add_comm]

/-- Floor coefficient of the inverse of a power `z ^ k`. -/
theorem cofinalFloor_inv_of_eq_zpow {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) {h : G} {k : ℤ}
    (hh : h = z ^ k) : cofinalFloor z h⁻¹ = -k := by
  rw [hh, ← zpow_neg, cofinalFloor_zpow hz1 hzc]

/-- Floor coefficient of `h⁻¹` when `z ^ (cofinalFloor z h) < h` and `z` is central. -/
theorem cofinalFloor_inv_of_zpow_lt {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) {h : G} (hlt : z ^ cofinalFloor z h < h) :
    cofinalFloor z h⁻¹ = -cofinalFloor z h - 1 := by
  set k := cofinalFloor z h
  have h1 : z ^ (-k - 1) < h⁻¹ := by
    have hs := (mul_lt_mul_iff_left (z ^ (-k - 1) * h⁻¹)).mpr
      (lt_zpow_cofinalFloor_add_one hz1 hzc h)
    have hr : z ^ (-k - 1) * h⁻¹ * z ^ (k + 1) = h⁻¹ := by
      rw [mul_assoc, mul_zpow_of_mem_center hz, ← mul_assoc, ← zpow_add,
        show -k - 1 + (k + 1) = 0 by omega, zpow_zero, one_mul]
    rwa [show z ^ (-k - 1) * h⁻¹ * h = z ^ (-k - 1) by group, hr] at hs
  have h2 : h⁻¹ < z ^ (-k) := by
    have hs := (mul_lt_mul_iff_left (z ^ (-k) * h⁻¹)).mpr hlt
    have hl : z ^ (-k) * h⁻¹ * z ^ k = h⁻¹ := by
      rw [mul_assoc, mul_zpow_of_mem_center hz, ← mul_assoc, ← zpow_add, neg_add_cancel,
        zpow_zero, one_mul]
    rwa [hl, show z ^ (-k) * h⁻¹ * h = z ^ (-k) by group] at hs
  exact (cofinalFloor_eq_iff hz1 hzc).mpr ⟨h1.le, by rwa [show -k - 1 + 1 = -k by omega]⟩

/-- Floor coefficient of `h⁻¹` for any `h : G` when `z` is central, positive, and cofinal. -/
theorem cofinalFloor_inv {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z) (hzc : IsCofinal z)
    (h : G) :
    cofinalFloor z h⁻¹ =
      (have := Classical.propDecidable
      if h = z ^ cofinalFloor z h then -cofinalFloor z h else -cofinalFloor z h - 1) := by
  classical
  split_ifs with heq
  · exact cofinalFloor_inv_of_eq_zpow hz1 hzc heq
  · exact cofinalFloor_inv_of_zpow_lt hz hz1 hzc
      ((zpow_cofinalFloor_le hz1 hzc h).lt_of_ne fun h' ↦ heq h'.symm)

/-- Quasi-morphism bounds for `cofinalFloor z`: `cofinalFloor z (g * h)` equals either
`cofinalFloor z g + cofinalFloor z h` or `cofinalFloor z g + cofinalFloor z h + 1`. -/
theorem cofinalFloor_mul_bounds {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (g h : G) :
    cofinalFloor z g + cofinalFloor z h ≤ cofinalFloor z (g * h) ∧
      cofinalFloor z (g * h) ≤ cofinalFloor z g + cofinalFloor z h + 1 := by
  set a := cofinalFloor z g; set b := cofinalFloor z h
  have hlo : z ^ (a + b) ≤ g * h :=
    calc z ^ (a + b) = z ^ b * z ^ a := by rw [add_comm, zpow_add]
      _ ≤ z ^ b * g := (mul_le_mul_iff_left _).mpr (zpow_cofinalFloor_le hz1 hzc g)
      _ = g * z ^ b := (mul_zpow_of_mem_center hz b g).symm
      _ ≤ g * h := (mul_le_mul_iff_left g).mpr (zpow_cofinalFloor_le hz1 hzc h)
  have hhi : g * h < z ^ (a + b + 2) :=
    calc g * h < g * z ^ (b + 1) :=
          (mul_lt_mul_iff_left g).mpr (lt_zpow_cofinalFloor_add_one hz1 hzc h)
      _ = z ^ (b + 1) * g := mul_zpow_of_mem_center hz (b + 1) g
      _ < z ^ (b + 1) * z ^ (a + 1) :=
          (mul_lt_mul_iff_left _).mpr (lt_zpow_cofinalFloor_add_one hz1 hzc g)
      _ = z ^ (a + b + 2) := by rw [← zpow_add]; congr 1; omega
  have := (zpow_lt_zpow_iff_right_of_one_lt hz1).mp
    (hlo.trans_lt (lt_zpow_cofinalFloor_add_one hz1 hzc (g * h)))
  have := (zpow_lt_zpow_iff_right_of_one_lt hz1).mp
    ((zpow_cofinalFloor_le hz1 hzc (g * h)).trans_lt hhi)
  omega

/-- The coboundary defect `cofinalFloor z (g * h) - cofinalFloor z g - cofinalFloor z h` takes
values in `{0, 1}`. -/
theorem cofinalFloor_mul_sub_eq_zero_or_one {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (g h : G) :
    cofinalFloor z (g * h) - cofinalFloor z g - cofinalFloor z h = 0 ∨
      cofinalFloor z (g * h) - cofinalFloor z g - cofinalFloor z h = 1 := by
  have ⟨_, _⟩ := cofinalFloor_mul_bounds hz hz1 hzc g h; omega

/-- Superadditivity and unit-defect subadditivity of `n ↦ cofinalFloor z (h ^ n)`. -/
theorem cofinalFloor_pow_superadditive {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (h : G) (m n : ℕ) :
    cofinalFloor z (h ^ m) + cofinalFloor z (h ^ n) ≤ cofinalFloor z (h ^ (m + n)) ∧
      cofinalFloor z (h ^ (m + n)) ≤ cofinalFloor z (h ^ m) + cofinalFloor z (h ^ n) + 1 := by
  rw [pow_add]; exact cofinalFloor_mul_bounds hz hz1 hzc (h ^ m) (h ^ n)

/-- Linear bounds on `cofinalFloor z (h ^ n)` in terms of `n` and `cofinalFloor z h`. -/
theorem cofinalFloor_pow_bounds {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (h : G) (n : ℕ) :
    (n : ℤ) * cofinalFloor z h ≤ cofinalFloor z (h ^ n) ∧
      cofinalFloor z (h ^ n) ≤ (n : ℤ) * (cofinalFloor z h + 1) := by
  induction n with
  | zero => simp [cofinalFloor_one hz1 hzc]
  | succ k ih =>
    have ⟨h1, h2⟩ := cofinalFloor_pow_superadditive hz hz1 hzc h k 1
    rw [pow_one] at h1 h2; push_cast; constructor <;> linarith

private lemma isCofinal_of_pos_root_gen {w : G} (hw1 : 1 < w) (hwc : w ∈ Subgroup.center G)
    {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hwr : ∀ s ∈ S, ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ s ^ m = w ^ n) : IsCofinal w := by
  let H : Subgroup G :=
    { carrier := {g : G | ∃ k : ℤ, w ^ (-k) < g ∧ g < w ^ k}
      one_mem' := by
        refine ⟨1, ?_, by simpa using hw1⟩
        simpa using (zpow_lt_zpow_iff_right_of_one_lt hw1).mpr (show (-1 : ℤ) < 0 by omega)
      mul_mem' := by
        rintro a b ⟨k, ha1, ha2⟩ ⟨l, hb1, hb2⟩
        refine ⟨k + l, ?_, ?_⟩
        · calc w ^ (-(k + l)) = w ^ (-l) * w ^ (-k) := by rw [neg_add, add_comm, zpow_add]
            _ < w ^ (-l) * a := (mul_lt_mul_iff_left _).mpr ha1
            _ = a * w ^ (-l) := (mul_zpow_of_mem_center hwc (-l) a).symm
            _ < a * b := (mul_lt_mul_iff_left a).mpr hb1
        · calc a * b < a * w ^ l := (mul_lt_mul_iff_left a).mpr hb2
            _ = w ^ l * a := mul_zpow_of_mem_center hwc l a
            _ < w ^ l * w ^ k := (mul_lt_mul_iff_left _).mpr ha2
            _ = w ^ (k + l) := by rw [← zpow_add, add_comm]
      inv_mem' := by
        rintro a ⟨k, ha1, ha2⟩; refine ⟨k, ?_, ?_⟩
        · have h1 := (mul_lt_mul_iff_left (w ^ (-k) * a⁻¹)).mpr ha2
          have hr : w ^ (-k) * a⁻¹ * w ^ k = a⁻¹ := by
            rw [mul_assoc, mul_zpow_of_mem_center hwc, ← mul_assoc, ← zpow_add, neg_add_cancel,
              zpow_zero, one_mul]
          rwa [show w ^ (-k) * a⁻¹ * a = w ^ (-k) by group, hr] at h1
        · have h2 := (mul_lt_mul_iff_left (w ^ k * a⁻¹)).mpr ha1
          have hl : w ^ k * a⁻¹ * w ^ (-k) = a⁻¹ := by
            rw [mul_assoc, mul_zpow_of_mem_center hwc, ← mul_assoc, ← zpow_add, add_neg_cancel,
              zpow_zero, one_mul]
          rwa [hl, show w ^ k * a⁻¹ * a = w ^ k by group] at h2 }
  have hmem_gt : ∀ {u : G} {p q : ℤ}, 1 < u → p ≠ 0 → u ^ p = w ^ q → u ∈ H := by
    intro u p q hu1 hp hup
    have hpair : ∃ p' q' : ℤ, 0 < p' ∧ 0 < q' ∧ u ^ p' = w ^ q' := by
      rcases lt_or_gt_of_ne hp with hplt | hpgt
      · have hqlt : q < 0 := (zpow_lt_zpow_iff_right_of_one_lt hw1).mp <| by
          rw [zpow_zero, ← hup]; simpa only [zpow_zero] using
            (zpow_lt_zpow_iff_right_of_one_lt hu1).mpr hplt
        exact ⟨-p, -q, neg_pos.mpr hplt, neg_pos.mpr hqlt, by rw [zpow_neg, zpow_neg, hup]⟩
      · have hqgt : 0 < q := (zpow_lt_zpow_iff_right_of_one_lt hw1).mp <| by
          rw [zpow_zero, ← hup]; simpa only [zpow_zero] using
            (zpow_lt_zpow_iff_right_of_one_lt hu1).mpr hpgt
        exact ⟨p, q, hpgt, hqgt, hup⟩
    obtain ⟨p', q', hp', hq', hup'⟩ := hpair
    refine ⟨q' + 1,
      ((zpow_lt_zpow_iff_right_of_one_lt hw1).mpr (show -(q' + 1) < 0 by omega)).trans
        (by simpa only [zpow_zero] using hu1), ?_⟩
    have h1 : u ≤ u ^ p' := by
      simpa only [zpow_one] using
        (zpow_le_zpow_iff_right_of_one_lt hu1).mpr (by omega : (1 : ℤ) ≤ p')
    exact h1.trans_lt (hup'.symm ▸ (zpow_lt_zpow_iff_right_of_one_lt hw1).mpr (by omega))
  have hSH : S ⊆ H := fun s hs ↦ by
    obtain ⟨m, _, hm, _, hsm⟩ := hwr s hs
    rcases lt_trichotomy 1 s with hsgt | rfl | hslt
    · exact hmem_gt hsgt hm hsm
    · exact H.one_mem
    · change s ∈ H; rw [← H.inv_mem_iff]
      exact hmem_gt (Left.one_lt_inv_iff.mpr hslt) (neg_ne_zero.mpr hm)
        (by rwa [inv_zpow, zpow_neg, inv_inv])
  have htop : H = ⊤ := eq_top_iff.mpr (by rw [← hS, Subgroup.closure_le]; exact hSH)
  exact (isCofinal_iff_exists_zpow_lt_and_lt hw1).mpr fun g ↦ by change g ∈ H; rw [htop]; trivial

/-- **Root-Generation Cofinality Criterion.** If a nontrivial left-ordered group `G` is generated by
a set `S` whose elements all have nonzero integer powers equal to nonzero integer powers of a
central element `z`, then `z` is cofinal in `G`. -/
theorem isCofinal_of_closure_eq_top_of_zpow_eq [Nontrivial G] {z : G}
    (hz : z ∈ Subgroup.center G) {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hroot : ∀ s ∈ S, ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ s ^ m = z ^ n) : IsCofinal z := by
  have hz_ne : z ≠ 1 := by
    rintro rfl
    have hsub : S ⊆ (⊥ : Subgroup G) := fun s hs ↦ by
      obtain ⟨m, _, hm, _, hsm⟩ := hroot s hs; rw [one_zpow] at hsm
      have hnat : s ^ m.natAbs = 1 := by
        cases m with | ofNat k => simpa using hsm | negSucc k => simpa [zpow_negSucc] using hsm
      exact Subgroup.mem_bot.mpr <|
        @eq_of_pow_eq_pow_of_commute G _ (isMulTorsionFree_of_mulLeftMono (G := G)) m.natAbs
          (Int.natAbs_ne_zero.mpr hm) s 1 (Commute.one_right s) (by simpa using hnat)
    have hbot : (⊤ : Subgroup G) ≤ ⊥ := by rw [← hS, Subgroup.closure_le]; exact hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne G
    exact hab ((Subgroup.mem_bot.mp (hbot trivial)).trans (Subgroup.mem_bot.mp (hbot trivial)).symm)
  rcases lt_or_gt_of_ne hz_ne with hzlt | hzgt
  · rw [← isCofinal_inv_iff]
    refine isCofinal_of_pos_root_gen (Left.one_lt_inv_iff.mpr hzlt)
      (Subgroup.inv_mem (Subgroup.center G) hz) hS fun s hs ↦ ?_
    obtain ⟨m, n, hm, hn, hsm⟩ := hroot s hs
    exact ⟨m, -n, hm, neg_ne_zero.mpr hn, by simpa only [inv_zpow, zpow_neg, inv_inv] using hsm⟩
  · exact isCofinal_of_pos_root_gen hzgt hz hS hroot

/-- Sharpness witness for `isCofinal_of_closure_eq_top_of_zpow_eq`: in `PUnit`, `1` is central and
generates `⊤` via `1 ^ 1 = 1 ^ 1`, yet `1` is not cofinal. -/
theorem not_isCofinal_one_punit : ¬ IsCofinal (1 : PUnit) := fun h ↦ h.ne_one rfl

end Cofinal
end Group

/-! ### Inhomogeneous circular orderings and equivalence with homogeneous circular orders -/

namespace Order.Circular
section InhomCircularOrder

/-- An **inhomogeneous circular ordering** on a group `G` is a normalized $\{0, 1\}$-valued
$2$-cocycle `f : G → G → ℤ` satisfying `f g g⁻¹ = 1` for all `g ≠ 1`. -/
class IsInhomCircularOrder {G : Type*} [Group G] (f : G → G → ℤ) : Prop where
  /-- Every value of `f` is `0` or `1`. -/
  zero_or_one : ∀ g₁ g₂ : G, f g₁ g₂ = 0 ∨ f g₁ g₂ = 1
  /-- For every non-identity element `g`, `f g g⁻¹ = 1`. -/
  mul_inv_eq_one : ∀ g : G, g ≠ 1 → f g g⁻¹ = 1
  /-- Left normalization: `f 1 g = 0`. -/
  one_left : ∀ g : G, f 1 g = 0
  /-- Right normalization: `f g 1 = 0`. -/
  one_right : ∀ g : G, f g 1 = 0
  /-- Inhomogeneous $2$-cocycle identity. -/
  cocycle : ∀ g₁ g₂ g₃ : G, f g₂ g₃ - f (g₁ * g₂) g₃ + f g₁ (g₂ * g₃) - f g₁ g₂ = 0

@[simp, grind =]
theorem isInhomCircularOrder_iff {G : Type*} [Group G] {f : G → G → ℤ} :
    IsInhomCircularOrder f ↔
      (∀ g₁ g₂ : G, f g₁ g₂ = 0 ∨ f g₁ g₂ = 1) ∧
      (∀ g : G, g ≠ 1 → f g g⁻¹ = 1) ∧
      (∀ g : G, f 1 g = 0 ∧ f g 1 = 0) ∧
      (∀ g₁ g₂ g₃ : G, f g₂ g₃ - f (g₁ * g₂) g₃ + f g₁ (g₂ * g₃) - f g₁ g₂ = 0) :=
  ⟨fun h ↦ ⟨h.zero_or_one, h.mul_inv_eq_one, fun g ↦ ⟨h.one_left g, h.one_right g⟩, h.cocycle⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun g ↦ (h3 g).1, fun g ↦ (h3 g).2, h4⟩⟩

/-- A group `G` is **circularly orderable** if it admits an inhomogeneous circular ordering. -/
def IsCircularlyOrderable (G : Type*) [Group G] : Prop := ∃ f : G → G → ℤ, IsInhomCircularOrder f

/-- Definitional unfolding of `Order.Circular.IsCircularlyOrderable`. -/
theorem isCircularlyOrderable_def (G : Type*) [Group G] :
    IsCircularlyOrderable G = ∃ f : G → G → ℤ, IsInhomCircularOrder f := rfl

@[simp, grind =] theorem isCircularlyOrderable_iff {G : Type*} [Group G] :
    IsCircularlyOrderable G ↔ ∃ f : G → G → ℤ, IsInhomCircularOrder f := Iff.rfl

variable {G : Type*} [Group G]

private noncomputable def nonIdInd (g : G) : ℤ :=
  have := Classical.propDecidable; if g = 1 then 0 else 1

/-- Homogeneous circular order cocycle `G³ → {-1, 0, 1}` associated to `f : G → G → ℤ`. -/
noncomputable def toHomCircularOrder (f : G → G → ℤ) (t : G × G × G) : ℤ :=
  have := Classical.propDecidable
  if t ∈ tripleDiag G then 0 else 1 - 2 * f (t.1⁻¹ * t.2.1) (t.2.1⁻¹ * t.2.2)

/-- Definitional unfolding of `Order.Circular.toHomCircularOrder`. -/
theorem toHomCircularOrder_def (f : G → G → ℤ) (t : G × G × G) :
    toHomCircularOrder f t =
      (have := Classical.propDecidable
      if t ∈ tripleDiag G then 0 else 1 - 2 * f (t.1⁻¹ * t.2.1) (t.2.1⁻¹ * t.2.2)) := rfl

/-- Inhomogeneous circular ordering `G → G → ℤ` associated to `φ : G³ → {-1, 0, 1}`. -/
noncomputable def ofHomCircularOrder (φ : G × G × G → ℤ) (g₁ g₂ : G) : ℤ :=
  have := Classical.propDecidable
  if g₁ = 1 ∨ g₂ = 1 then 0 else if g₁ * g₂ = 1 then 1 else (1 - φ (1, g₁, g₁ * g₂)) / 2

/-- Definitional unfolding of `Order.Circular.ofHomCircularOrder`. -/
theorem ofHomCircularOrder_def (φ : G × G × G → ℤ) (g₁ g₂ : G) :
    ofHomCircularOrder φ g₁ g₂ =
      (have := Classical.propDecidable
      if g₁ = 1 ∨ g₂ = 1 then 0 else if g₁ * g₂ = 1 then 1 else (1 - φ (1, g₁, g₁ * g₂)) / 2) :=
  rfl

private theorem toHomCircularOrder_eq_coboundary {f : G → G → ℤ} (hf : IsInhomCircularOrder f)
    (g₀ g₁ g₂ : G) :
    toHomCircularOrder f (g₀, g₁, g₂) =
      nonIdInd (g₀⁻¹ * g₁) + nonIdInd (g₁⁻¹ * g₂) - nonIdInd (g₀⁻¹ * g₂) -
        2 * f (g₀⁻¹ * g₁) (g₁⁻¹ * g₂) := by
  classical
  simp only [toHomCircularOrder_def, nonIdInd, mem_tripleDiag_iff]
  by_cases h01 : g₀ = g₁; · subst h01; simp [hf.one_left]
  by_cases h12 : g₁ = g₂; · subst h12; simp [hf.one_right]
  by_cases h02 : g₀ = g₂
  · subst h02
    have hne : g₀⁻¹ * g₁ ≠ 1 := fun h ↦ h01 (inv_mul_eq_one.mp h)
    have hinv : g₁⁻¹ * g₀ = (g₀⁻¹ * g₁)⁻¹ := by group
    have hne2 : g₁⁻¹ * g₀ ≠ 1 := fun h ↦ h12 (inv_mul_eq_one.mp h)
    simp only [h01, h12, hne, hne2, inv_mul_cancel, or_true, ↓reduceIte]
    rw [hinv, hf.mul_inv_eq_one _ hne]; omega
  · have h1 : g₀⁻¹ * g₁ ≠ 1 := fun h ↦ h01 (inv_mul_eq_one.mp h)
    have h2 : g₁⁻¹ * g₂ ≠ 1 := fun h ↦ h12 (inv_mul_eq_one.mp h)
    have h3 : g₀⁻¹ * g₂ ≠ 1 := fun h ↦ h02 (inv_mul_eq_one.mp h)
    simp only [h01, h12, h02, h1, h2, h3, or_self, ↓reduceIte]; omega

private theorem two_mul_ofHomCircularOrder {φ : G × G × G → ℤ}
    (hφ : IsLeftInvariantCircularOrder φ) (a b : G) :
    2 * ofHomCircularOrder φ a b =
      nonIdInd a + nonIdInd b - nonIdInd (a * b) - φ (1, a, a * b) := by
  classical
  simp only [ofHomCircularOrder_def, nonIdInd]
  by_cases ha : a = 1
  · subst ha; simp [(hφ.1.eq_zero_iff (1, 1, b)).mpr (Or.inl rfl)]
  by_cases hb : b = 1
  · subst hb; simp [(hφ.1.eq_zero_iff (1, a, a)).mpr (Or.inr (Or.inl rfl))]
  by_cases hab : a * b = 1
  · simp [ha, hb, hab, (hφ.1.eq_zero_iff (1, a, 1)).mpr (Or.inr (Or.inr rfl))]
  · have hnot : (1, a, a * b) ∉ tripleDiag G := by
      simp only [mem_tripleDiag_iff, not_or]
      exact ⟨Ne.symm ha, fun h ↦ hb (by simpa using congrArg (a⁻¹ * ·) h.symm), Ne.symm hab⟩
    simp only [ha, hb, hab, or_self, ↓reduceIte]
    rcases hφ.1.val_cases (1, a, a * b) with h | h | h
    · rw [h]; omega
    · exact absurd ((hφ.1.eq_zero_iff _).mp h) hnot
    · rw [h]; omega

/-- `toHomCircularOrder f` is a left-invariant homogeneous circular order cocycle whenever `f` is
an inhomogeneous circular ordering. -/
theorem IsInhomCircularOrder.isLeftInvariantCircularOrder_toHom {f : G → G → ℤ}
    (hf : IsInhomCircularOrder f) : IsLeftInvariantCircularOrder (toHomCircularOrder f) := by
  classical
  refine ⟨⟨fun ⟨x, y, z⟩ ↦ ?_, fun ⟨x, y, z⟩ ↦ ?_, fun g₀ g₁ g₂ g₃ ↦ ?_⟩, fun h g₀ g₁ g₂ ↦ ?_⟩
  · simp only [toHomCircularOrder_def]; split_ifs
    · exact Or.inr (Or.inl rfl)
    · rcases hf.zero_or_one (x⁻¹ * y) (y⁻¹ * z) with hv | hv <;> rw [hv] <;> omega
  · simp only [toHomCircularOrder_def]; split_ifs with hd
    · exact iff_of_true rfl hd
    · refine iff_of_false ?_ hd
      rcases hf.zero_or_one (x⁻¹ * y) (y⁻¹ * z) with hv | hv <;> rw [hv] <;> omega
  · rw [toHomCircularOrder_eq_coboundary hf, toHomCircularOrder_eq_coboundary hf,
      toHomCircularOrder_eq_coboundary hf, toHomCircularOrder_eq_coboundary hf]
    have hc := hf.cocycle (g₀⁻¹ * g₁) (g₁⁻¹ * g₂) (g₂⁻¹ * g₃)
    rw [show g₀⁻¹ * g₂ = (g₀⁻¹ * g₁) * (g₁⁻¹ * g₂) by group,
      show g₁⁻¹ * g₃ = (g₁⁻¹ * g₂) * (g₂⁻¹ * g₃) by group]; linarith
  · have hmem : (h * g₀, h * g₁, h * g₂) ∈ tripleDiag G ↔ (g₀, g₁, g₂) ∈ tripleDiag G := by
      simp [mem_tripleDiag_iff]
    simp only [toHomCircularOrder_def, hmem]
    rw [show (h * g₀)⁻¹ * (h * g₁) = g₀⁻¹ * g₁ by group,
      show (h * g₁)⁻¹ * (h * g₂) = g₁⁻¹ * g₂ by group]

/-- `ofHomCircularOrder φ` is an inhomogeneous circular ordering whenever `φ` is a left-invariant
homogeneous circular order cocycle. -/
theorem IsLeftInvariantCircularOrder.isInhomCircularOrder_ofHom {φ : G × G × G → ℤ}
    (hφ : IsLeftInvariantCircularOrder φ) : IsInhomCircularOrder (ofHomCircularOrder φ) where
  zero_or_one a b := by
    classical
    simp only [ofHomCircularOrder_def]; split_ifs with h1 h2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hφ.1.val_cases (1, a, a * b) with hv | hv | hv
      · rw [hv]; exact Or.inr rfl
      · exfalso; have hd := (hφ.1.eq_zero_iff _).mp hv
        simp only [mem_tripleDiag_iff] at hd; push Not at h1
        rcases hd with h | h | h
        · exact h1.1 h.symm
        · exact h1.2 (by simpa using congrArg (a⁻¹ * ·) h.symm)
        · exact h2 h.symm
      · rw [hv]; exact Or.inl rfl
  mul_inv_eq_one g hg := by classical simp [ofHomCircularOrder_def, hg, inv_ne_one.mpr hg]
  one_left g := by classical simp [ofHomCircularOrder_def]
  one_right g := by classical simp [ofHomCircularOrder_def]
  cocycle g₁ g₂ g₃ := by
    have h1 := two_mul_ofHomCircularOrder hφ g₂ g₃
    have h2 := two_mul_ofHomCircularOrder hφ (g₁ * g₂) g₃
    have h3 := two_mul_ofHomCircularOrder hφ g₁ (g₂ * g₃)
    have h4 := two_mul_ofHomCircularOrder hφ g₁ g₂
    have hinv : φ (1, g₂, g₂ * g₃) = φ (g₁, g₁ * g₂, g₁ * g₂ * g₃) := by
      simpa only [mul_one, mul_assoc] using hφ.2 g₁ 1 g₂ (g₂ * g₃)
    have hc := hφ.1.cocycle 1 g₁ (g₁ * g₂) (g₁ * g₂ * g₃)
    rw [← mul_assoc] at h3; linarith

@[simp, grind =]
theorem ofHomCircularOrder_toHomCircularOrder {f : G → G → ℤ} (hf : IsInhomCircularOrder f) :
    ofHomCircularOrder (toHomCircularOrder f) = f := by
  funext a b
  have h1 := two_mul_ofHomCircularOrder hf.isLeftInvariantCircularOrder_toHom a b
  have h2 := toHomCircularOrder_eq_coboundary hf 1 a (a * b)
  simp only [inv_one, one_mul, inv_mul_cancel_left] at h2; linarith

theorem toHomCircularOrder_ofHomCircularOrder {φ : G × G × G → ℤ}
    (hφ : IsLeftInvariantCircularOrder φ) : toHomCircularOrder (ofHomCircularOrder φ) = φ := by
  funext ⟨g₀, g₁, g₂⟩
  have h1 := toHomCircularOrder_eq_coboundary hφ.isInhomCircularOrder_ofHom g₀ g₁ g₂
  have h2 := two_mul_ofHomCircularOrder hφ (g₀⁻¹ * g₁) (g₁⁻¹ * g₂)
  rw [show g₀⁻¹ * g₁ * (g₁⁻¹ * g₂) = g₀⁻¹ * g₂ by group] at h2
  have hinv : φ (1, g₀⁻¹ * g₁, g₀⁻¹ * g₂) = φ (g₀, g₁, g₂) := by
    simpa only [mul_one, mul_inv_cancel_left] using hφ.2 g₀ 1 (g₀⁻¹ * g₁) (g₀⁻¹ * g₂)
  linarith

/-- Canonical bijection between inhomogeneous circular orderings and left-invariant homogeneous
circular order cocycles on `G`. -/
noncomputable def inhomEquivLeftInvariantCircularOrder :
    {f : G → G → ℤ // IsInhomCircularOrder f} ≃
      {φ : G × G × G → ℤ // IsLeftInvariantCircularOrder φ} where
  toFun f := ⟨toHomCircularOrder f.val, f.property.isLeftInvariantCircularOrder_toHom⟩
  invFun φ := ⟨ofHomCircularOrder φ.val, φ.property.isInhomCircularOrder_ofHom⟩
  left_inv f := Subtype.ext (ofHomCircularOrder_toHomCircularOrder f.property)
  right_inv φ := Subtype.ext (toHomCircularOrder_ofHomCircularOrder φ.property)

@[simp, grind =] theorem coe_inhomEquivLeftInvariantCircularOrder_apply
    (f : {f : G → G → ℤ // IsInhomCircularOrder f}) :
    (inhomEquivLeftInvariantCircularOrder f : G × G × G → ℤ) = toHomCircularOrder f.val := rfl

@[simp, grind =] theorem coe_inhomEquivLeftInvariantCircularOrder_symm_apply
    (φ : {φ : G × G × G → ℤ // IsLeftInvariantCircularOrder φ}) :
    (inhomEquivLeftInvariantCircularOrder.symm φ : G → G → ℤ) = ofHomCircularOrder φ.val := rfl

/-- Opposite (reversed) inhomogeneous circular ordering associated to `f : G → G → ℤ`. -/
noncomputable def reverseInhom (f : G → G → ℤ) (g₁ g₂ : G) : ℤ :=
  have := Classical.propDecidable
  if g₁ = 1 ∨ g₂ = 1 ∨ g₁ * g₂ = 1 then f g₁ g₂ else 1 - f g₁ g₂

/-- Definitional unfolding of `Order.Circular.reverseInhom`. -/
theorem reverseInhom_def (f : G → G → ℤ) (g₁ g₂ : G) :
    reverseInhom f g₁ g₂ =
      (have := Classical.propDecidable
      if g₁ = 1 ∨ g₂ = 1 ∨ g₁ * g₂ = 1 then f g₁ g₂ else 1 - f g₁ g₂) := rfl

/-- Reversing `f` corresponds to negating `toHomCircularOrder f`. -/
theorem reverseInhom_eq_ofHom_neg_toHom {f : G → G → ℤ} (hf : IsInhomCircularOrder f) :
    reverseInhom f = ofHomCircularOrder (fun t ↦ -toHomCircularOrder f t) := by
  classical
  funext a b
  simp only [reverseInhom_def, ofHomCircularOrder_def, toHomCircularOrder_def, mem_tripleDiag_iff]
  by_cases ha : a = 1
  · subst ha; simp [hf.one_left]
  by_cases hb : b = 1
  · subst hb; simp [hf.one_right]
  by_cases hab : a * b = 1
  · have hbi : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
    subst hbi; simp [ha, hb, hf.mul_inv_eq_one a ha]
  · have hab' : a ≠ a * b := fun h ↦ hb (by simpa using congrArg (a⁻¹ * ·) h.symm)
    simp only [ha, hb, hab, Ne.symm ha, hab', Ne.symm hab, or_self, ↓reduceIte,
      inv_one, one_mul, inv_mul_cancel_left]; omega

/-- The reversal `reverseInhom f` of an inhomogeneous circular ordering is an inhomogeneous circular
ordering. -/
theorem IsInhomCircularOrder.reverse {f : G → G → ℤ} (hf : IsInhomCircularOrder f) :
    IsInhomCircularOrder (reverseInhom f) := by
  rw [reverseInhom_eq_ofHom_neg_toHom hf]
  have hφ := hf.isLeftInvariantCircularOrder_toHom
  have hneg : IsLeftInvariantCircularOrder (fun t ↦ -toHomCircularOrder f t) :=
    ⟨⟨fun t ↦ by dsimp only; rcases hφ.1.val_cases t with h | h | h <;> rw [h] <;> omega,
      fun t ↦ by dsimp only; rw [neg_eq_zero]; exact hφ.1.eq_zero_iff t,
      fun g₀ g₁ g₂ g₃ ↦ by dsimp only; linarith [hφ.1.cocycle g₀ g₁ g₂ g₃]⟩,
      fun h g₀ g₁ g₂ ↦ congrArg Neg.neg (hφ.2 h g₀ g₁ g₂)⟩
  exact hneg.isInhomCircularOrder_ofHom

@[simp, grind =] theorem reverseInhom_reverseInhom (f : G → G → ℤ) :
    reverseInhom (reverseInhom f) = f := by
  classical funext a b; simp only [reverseInhom_def]; split_ifs <;> omega

/-- Pullback of an inhomogeneous circular ordering along an injective group homomorphism. -/
theorem IsInhomCircularOrder.compHom_of_injective {H : Type*} [Group H] {f : G → G → ℤ}
    (hf : IsInhomCircularOrder f) (φ : H →* G) (hφ : Function.Injective φ) :
    IsInhomCircularOrder (fun a b ↦ f (φ a) (φ b)) where
  zero_or_one a b := hf.zero_or_one (φ a) (φ b)
  mul_inv_eq_one a ha := by
    rw [map_inv]; exact hf.mul_inv_eq_one (φ a) fun h ↦ ha (hφ (h.trans φ.map_one.symm))
  one_left a := by rw [map_one]; exact hf.one_left (φ a)
  one_right a := by rw [map_one]; exact hf.one_right (φ a)
  cocycle a b c := by simpa only [map_mul] using hf.cocycle (φ a) (φ b) (φ c)

/-- Circular orderability pulls back along injective group homomorphisms. -/
theorem IsCircularlyOrderable.of_injective {H : Type*} [Group H] (hG : IsCircularlyOrderable G)
    (φ : H →* G) (hφ : Function.Injective φ) : IsCircularlyOrderable H :=
  let ⟨f, hf⟩ := hG; ⟨fun a b ↦ f (φ a) (φ b), hf.compHom_of_injective φ hφ⟩

/-- Every subgroup of a circularly orderable group is circularly orderable. -/
theorem IsCircularlyOrderable.subgroup (hG : IsCircularlyOrderable G) (K : Subgroup G) :
    IsCircularlyOrderable K := hG.of_injective K.subtype K.subtype_injective

end InhomCircularOrder
end Order.Circular

/-- Group isomorphisms preserve circular orderability. -/
theorem MulEquiv.isCircularlyOrderable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Order.Circular.IsCircularlyOrderable G ↔ Order.Circular.IsCircularlyOrderable H :=
  ⟨fun hG ↦ hG.of_injective e.symm.toMonoidHom e.symm.injective,
    fun hH ↦ hH.of_injective e.toMonoidHom e.injective⟩

/-! ### Central extension of a circularly ordered group and lift--quotient correspondence -/

namespace Order.Circular

/-- The central extension of a group `G` by `ℤ` associated to a $2$-cocycle `f : G → G → ℤ`, with
underlying set `ℤ × G`. -/
@[ext]
structure CircularExtension {G : Type*} (f : G → G → ℤ) where
  /-- The central integer coordinate. -/
  z : ℤ
  /-- The base group coordinate. -/
  g : G

namespace CircularExtension
variable {G : Type*} [Group G] {f : G → G → ℤ}

/-- Multiplication on `CircularExtension f`: `(a, g) * (b, h) = (a + b + f g h, g * h)`. -/
instance instMul : Mul (CircularExtension f) where
  mul x y := ⟨x.z + y.z + f x.g y.g, x.g * y.g⟩

/-- Identity element `(0, 1)` of `CircularExtension f`. -/
instance instOne : One (CircularExtension f) where one := ⟨0, 1⟩

/-- Inversion on `CircularExtension f`: `(a, g)⁻¹ = (-a - f g g⁻¹, g⁻¹)`. -/
instance instInv : Inv (CircularExtension f) where inv x := ⟨-x.z - f x.g x.g⁻¹, x.g⁻¹⟩

@[simp, grind =] theorem mul_z (x y : CircularExtension f) : (x * y).z = x.z + y.z + f x.g y.g :=
  rfl

@[simp, grind =] theorem mul_g (x y : CircularExtension f) : (x * y).g = x.g * y.g := rfl

@[simp, grind =] theorem one_z : (1 : CircularExtension f).z = 0 := rfl

@[simp, grind =] theorem one_g : (1 : CircularExtension f).g = 1 := rfl

@[simp, grind =] theorem inv_z (x : CircularExtension f) : x⁻¹.z = -x.z - f x.g x.g⁻¹ := rfl

@[simp, grind =] theorem inv_g (x : CircularExtension f) : x⁻¹.g = x.g⁻¹ := rfl

/-- Canonical positive cone `{(k, g) | k > 0 ∨ (k = 0 ∧ g ≠ 1)}` of `CircularExtension f`. -/
def positiveCone (f : G → G → ℤ) : Set (CircularExtension f) :=
  {x | 0 < x.z ∨ (x.z = 0 ∧ x.g ≠ 1)}

/-- Definitional unfolding of `CircularExtension.positiveCone`. -/
theorem positiveCone_def (f : G → G → ℤ) :
    positiveCone f = {x : CircularExtension f | 0 < x.z ∨ (x.z = 0 ∧ x.g ≠ 1)} := rfl

@[simp, grind =] theorem mem_positiveCone_iff {x : CircularExtension f} :
    x ∈ positiveCone f ↔ 0 < x.z ∨ (x.z = 0 ∧ x.g ≠ 1) := Iff.rfl

/-- Canonical order relation `x ≤ y ↔ x = y ∨ x⁻¹ * y ∈ positiveCone f`. -/
instance instLE : LE (CircularExtension f) where le x y := x = y ∨ x⁻¹ * y ∈ positiveCone f

/-- Canonical strict order relation `x < y ↔ x⁻¹ * y ∈ positiveCone f`. -/
instance instLT : LT (CircularExtension f) where lt x y := x⁻¹ * y ∈ positiveCone f

theorem le_iff (x y : CircularExtension f) : x ≤ y ↔ x = y ∨ x⁻¹ * y ∈ positiveCone f := Iff.rfl

theorem lt_iff (x y : CircularExtension f) : x < y ↔ x⁻¹ * y ∈ positiveCone f := Iff.rfl

/-- `CircularExtension f` is a group whenever `f` is an inhomogeneous circular ordering. -/
instance instGroup [hf : IsInhomCircularOrder f] : Group (CircularExtension f) where
  mul := (· * ·); one := 1; inv := Inv.inv
  mul_assoc a b c := by
    ext
    · simp only [mul_z, mul_g]; linarith [hf.cocycle a.g b.g c.g]
    · simp only [mul_g, mul_assoc]
  one_mul a := by ext <;> simp [hf.one_left]
  mul_one a := by ext <;> simp [hf.one_right]
  inv_mul_cancel a := by
    ext
    · simp only [mul_z, inv_z, inv_g, one_z]
      by_cases ha : a.g = 1
      · simp [ha, hf.one_left]
      · have h1 := hf.mul_inv_eq_one a.g ha
        have h2 := hf.mul_inv_eq_one a.g⁻¹ (inv_ne_one.mpr ha)
        rw [inv_inv] at h2; omega
    · simp

/-- `positiveCone f` is a left positive cone on `CircularExtension f`. -/
theorem isLeftPositiveCone_positiveCone [hf : IsInhomCircularOrder f] :
    Group.IsLeftPositiveCone (positiveCone f) := by
  refine ⟨fun a b ha hb ↦ ?_, fun h1 ↦ by simp at h1, fun x ↦ ?_⟩
  · rw [mem_positiveCone_iff] at ha hb ⊢
    rcases hf.zero_or_one a.g b.g with h0 | h1
    · rcases ha with ha | ⟨haz, hag⟩ <;> rcases hb with hb | ⟨hbz, hbg⟩
      · exact Or.inl (by simp [h0]; omega)
      · exact Or.inl (by simp [h0, hbz]; omega)
      · exact Or.inl (by simp [h0, haz]; omega)
      · refine Or.inr ⟨by simp [h0, haz, hbz], fun hab ↦ ?_⟩
        rw [eq_inv_of_mul_eq_one_right hab, hf.mul_inv_eq_one a.g hag] at h0; omega
    · exact Or.inl (by simp [h1]; omega)
  · rcases lt_trichotomy 0 x.z with hpos | hzero | hneg
    · exact Or.inr (Or.inl (Or.inl hpos))
    · by_cases hg : x.g = 1
      · exact Or.inl (CircularExtension.ext hzero.symm hg)
      · exact Or.inr (Or.inl (Or.inr ⟨hzero.symm, hg⟩))
    · refine Or.inr (Or.inr ?_); rw [mem_positiveCone_iff]
      by_cases hg : x.g = 1
      · left; simp [hg, hf.one_left]; omega
      · have h1 := hf.mul_inv_eq_one x.g hg
        by_cases hzm : x.z = -1
        · right; exact ⟨by simp [h1, hzm], inv_ne_one.mpr hg⟩
        · left; simp [h1]; omega

/-- Canonical left-invariant linear order on `CircularExtension f` induced by `positiveCone f`. -/
noncomputable instance instLinearOrder [hf : IsInhomCircularOrder f] :
    LinearOrder (CircularExtension f) := (isLeftPositiveCone_positiveCone (f := f)).linearOrder

/-- Left multiplication on `CircularExtension f` is monotone. -/
instance instMulLeftMono [hf : IsInhomCircularOrder f] : MulLeftMono (CircularExtension f) :=
  (isLeftPositiveCone_positiveCone (f := f)).mulLeftMono

@[simp, grind =] theorem one_lt_iff [hf : IsInhomCircularOrder f] {x : CircularExtension f} :
    1 < x ↔ 0 < x.z ∨ (x.z = 0 ∧ x.g ≠ 1) := by
  change (1 : CircularExtension f)⁻¹ * x ∈ positiveCone f ↔ _
  rw [inv_one, one_mul, mem_positiveCone_iff]

/-- The canonical central generator `z_f = (1, 1)` of `CircularExtension f`. -/
def centralGen (f : G → G → ℤ) : CircularExtension f := ⟨1, 1⟩

/-- Definitional unfolding of `CircularExtension.centralGen`. -/
theorem centralGen_def (f : G → G → ℤ) : centralGen f = ⟨1, 1⟩ := rfl

@[simp, grind =] theorem centralGen_z : (centralGen f).z = 1 := rfl

@[simp, grind =] theorem centralGen_g : (centralGen f).g = 1 := rfl

@[simp, grind =] theorem centralGen_zpow [hf : IsInhomCircularOrder f] (k : ℤ) :
    (centralGen f) ^ k = ⟨k, 1⟩ := by
  have hnat : ∀ n : ℕ, (centralGen f) ^ n = ⟨n, 1⟩ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ m ih => rw [pow_succ, ih]; ext <;> simp [hf.one_left]
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n => rw [zpow_negSucc, hnat (n + 1)]; ext <;> simp [hf.one_left]; omega

/-- `centralGen f` belongs to the center of `CircularExtension f`. -/
theorem centralGen_mem_center [hf : IsInhomCircularOrder f] :
    centralGen f ∈ Subgroup.center (CircularExtension f) :=
  Subgroup.mem_center_iff.mpr fun x ↦ by ext <;> simp [hf.one_left, hf.one_right, add_comm]

/-- `centralGen f` is strictly positive in `CircularExtension f`. -/
theorem one_lt_centralGen [hf : IsInhomCircularOrder f] : 1 < centralGen f :=
  one_lt_iff.mpr (Or.inl one_pos)

/-- Every element `⟨k, g⟩` lies in `[(centralGen f) ^ k, (centralGen f) ^ (k + 1))`. -/
theorem centralGen_zpow_le_and_lt [hf : IsInhomCircularOrder f] (x : CircularExtension f) :
    (centralGen f) ^ x.z ≤ x ∧ x < (centralGen f) ^ (x.z + 1) := by
  rw [centralGen_zpow, centralGen_zpow]; constructor
  · by_cases hg : x.g = 1
    · left; ext <;> simp [hg]
    · right; rw [mem_positiveCone_iff]; right; simp [hf.one_left, hg]
  · change x⁻¹ * ⟨x.z + 1, 1⟩ ∈ positiveCone f; rw [mem_positiveCone_iff]
    by_cases hg : x.g = 1
    · left; simp [hg, hf.one_left]
    · right; simp [hf.one_right, hf.mul_inv_eq_one x.g hg, inv_ne_one.mpr hg]

/-- `centralGen f` is cofinal in `CircularExtension f`. -/
theorem isCofinal_centralGen [hf : IsInhomCircularOrder f] : Group.IsCofinal (centralGen f) :=
  (Group.isCofinal_iff_exists_zpow_le_lt one_lt_centralGen).mpr fun x ↦
    ⟨x.z, centralGen_zpow_le_and_lt x⟩

@[simp, grind =] theorem cofinalFloor_centralGen [hf : IsInhomCircularOrder f]
    (x : CircularExtension f) : Group.cofinalFloor (centralGen f) x = x.z :=
  (Group.cofinalFloor_eq_iff one_lt_centralGen isCofinal_centralGen).mpr
    (centralGen_zpow_le_and_lt x)

/-- Canonical central inclusion `Multiplicative ℤ →* CircularExtension f`, sending `k ↦ (k, 1)`. -/
def inl [hf : IsInhomCircularOrder f] : Multiplicative ℤ →* CircularExtension f where
  toFun k := ⟨k.toAdd, 1⟩; map_one' := rfl; map_mul' _ _ := by ext <;> simp [hf.one_left]

@[simp, grind =] theorem inl_apply [hf : IsInhomCircularOrder f] (k : Multiplicative ℤ) :
    inl (f := f) k = ⟨k.toAdd, 1⟩ := rfl

/-- `CircularExtension.inl` is injective. -/
theorem inl_injective [hf : IsInhomCircularOrder f] : Function.Injective (inl (f := f)) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (congrArg CircularExtension.z h)

/-- The range of `CircularExtension.inl` is `Subgroup.zpowers (centralGen f)`. -/
theorem range_inl [hf : IsInhomCircularOrder f] :
    (inl (f := f)).range = Subgroup.zpowers (centralGen f) := by
  ext x; simp only [MonoidHom.mem_range, Subgroup.mem_zpowers_iff, centralGen_zpow]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.toAdd, hk⟩, fun ⟨k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, hk⟩⟩

/-- Canonical quotient projection `CircularExtension f →* G`, sending `(k, g) ↦ g`. -/
def proj [hf : IsInhomCircularOrder f] : CircularExtension f →* G where
  toFun x := x.g; map_one' := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem proj_apply [hf : IsInhomCircularOrder f] (x : CircularExtension f) :
    proj x = x.g := rfl

/-- `CircularExtension.proj` is surjective. -/
theorem proj_surjective [hf : IsInhomCircularOrder f] : Function.Surjective (proj (f := f)) :=
  fun g ↦ ⟨⟨0, g⟩, rfl⟩

/-- Exactness of `1 → ℤ → CircularExtension f → G → 1`: `ker proj = range inl`. -/
theorem ker_proj [hf : IsInhomCircularOrder f] : (proj (f := f)).ker = (inl (f := f)).range := by
  ext x; simp only [MonoidHom.mem_ker, proj_apply, MonoidHom.mem_range]
  exact ⟨fun h ↦ ⟨Multiplicative.ofAdd x.z, CircularExtension.ext rfl h.symm⟩,
    fun ⟨_, hk⟩ ↦ hk ▸ rfl⟩

/-- Kernel of `proj` equals `Subgroup.zpowers (centralGen f)`. -/
theorem ker_proj_eq_zpowers [hf : IsInhomCircularOrder f] :
    (proj (f := f)).ker = Subgroup.zpowers (centralGen f) := ker_proj.trans range_inl

end CircularExtension

/-! ### Quotient circular ordering and lift--quotient correspondence -/

/-- Any cyclic subgroup generated by a central element is normal. -/
theorem normal_zpowers_of_mem_center {E : Type*} [Group E] {z : E}
    (hz : z ∈ Subgroup.center E) : (Subgroup.zpowers z).Normal where
  conj_mem y hy g := by
    obtain ⟨k, rfl⟩ := hy; dsimp only
    exact ⟨k, by rw [mul_zpow_of_mem_center hz k g, mul_inv_cancel_right]⟩

section QuotientCircularOrder
variable {E : Type*} [Group E] [LinearOrder E] [MulLeftMono E]

private lemma fundamentalRep_candidate {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : Group.IsCofinal z) (e : E) :
    ((z ^ (-Group.cofinalFloor z e) * e : E) : E ⧸ Subgroup.zpowers z) =
      (e : E ⧸ Subgroup.zpowers z) ∧
      1 ≤ z ^ (-Group.cofinalFloor z e) * e ∧ z ^ (-Group.cofinalFloor z e) * e < z := by
  have h0 : Group.cofinalFloor z (z ^ (-Group.cofinalFloor z e) * e) = 0 := by
    rw [Group.cofinalFloor_zpow_mul hz1 hzc, neg_add_cancel]
  refine ⟨?_, by simpa only [h0, zpow_zero] using
      Group.zpow_cofinalFloor_le hz1 hzc (z ^ (-Group.cofinalFloor z e) * e),
    by simpa only [h0, zero_add, zpow_one] using
      Group.lt_zpow_cofinalFloor_add_one hz1 hzc (z ^ (-Group.cofinalFloor z e) * e)⟩
  rw [QuotientGroup.eq]; refine ⟨Group.cofinalFloor z e, ?_⟩; dsimp only
  calc z ^ Group.cofinalFloor z e = e⁻¹ * z ^ Group.cofinalFloor z e * e := by
        rw [mul_zpow_of_mem_center hz]; group
    _ = (z ^ (-Group.cofinalFloor z e) * e)⁻¹ * e := by group

/-- Every coset in `E ⧸ Subgroup.zpowers z` has a unique representative in `[1, z)` when `z` is
central, positive, and cofinal. -/
theorem existsUnique_fundamentalRep {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : Group.IsCofinal z) (q : E ⧸ Subgroup.zpowers z) :
    ∃! x : E, (x : E ⧸ Subgroup.zpowers z) = q ∧ 1 ≤ x ∧ x < z := by
  induction q using QuotientGroup.induction_on with | _ e =>
  refine ⟨z ^ (-Group.cofinalFloor z e) * e, fundamentalRep_candidate hz hz1 hzc e, ?_⟩
  rintro y ⟨hyq, hy1, hyz⟩
  have hy0 : Group.cofinalFloor z y = 0 :=
    (Group.cofinalFloor_eq_iff hz1 hzc).mpr ⟨by simpa using hy1, by simpa using hyz⟩
  obtain ⟨k, hk⟩ := QuotientGroup.eq.mp hyq; dsimp only at hk
  have he : e = y * z ^ k := by rw [hk]; group
  have hfe : Group.cofinalFloor z e = k := by
    rw [he, Group.cofinalFloor_mul_zpow hz hz1 hzc, hy0, zero_add]
  rw [hfe, he, mul_zpow_of_mem_center hz k y]; group

/-- Canonical fundamental-domain representative of a coset `q : E ⧸ Subgroup.zpowers z` in `[1, z)`,
totalized to `1` if `z` is not central, positive, and cofinal. -/
noncomputable def fundamentalRep (z : E) (q : E ⧸ Subgroup.zpowers z) : E :=
  have := Classical.propDecidable
  if hcond : z ∈ Subgroup.center E ∧ 1 < z ∧ Group.IsCofinal z then
    Classical.choose (existsUnique_fundamentalRep hcond.1 hcond.2.1 hcond.2.2 q).exists
  else 1

/-- Definitional unfolding of `Order.Circular.fundamentalRep`. -/
theorem fundamentalRep_def (z : E) (q : E ⧸ Subgroup.zpowers z) :
    fundamentalRep z q =
      (have := Classical.propDecidable
      if hcond : z ∈ Subgroup.center E ∧ 1 < z ∧ Group.IsCofinal z then
        Classical.choose (existsUnique_fundamentalRep hcond.1 hcond.2.1 hcond.2.2 q).exists
      else 1) := rfl

private lemma fundamentalRep_spec {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : Group.IsCofinal z) (q : E ⧸ Subgroup.zpowers z) :
    ((fundamentalRep z q : E) : E ⧸ Subgroup.zpowers z) = q ∧
      1 ≤ fundamentalRep z q ∧ fundamentalRep z q < z := by
  classical
  have hcond : z ∈ Subgroup.center E ∧ 1 < z ∧ Group.IsCofinal z := ⟨hz, hz1, hzc⟩
  simp only [fundamentalRep_def, hcond]
  exact Classical.choose_spec (existsUnique_fundamentalRep hz hz1 hzc q).exists

@[simp, grind =] theorem mk_fundamentalRep {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : Group.IsCofinal z) (q : E ⧸ Subgroup.zpowers z) :
    ((fundamentalRep z q : E) : E ⧸ Subgroup.zpowers z) = q := (fundamentalRep_spec hz hz1 hzc q).1

/-- `1 ≤ fundamentalRep z q` for central positive cofinal `z`. -/
theorem one_le_fundamentalRep {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : Group.IsCofinal z) (q : E ⧸ Subgroup.zpowers z) : 1 ≤ fundamentalRep z q :=
  (fundamentalRep_spec hz hz1 hzc q).2.1

/-- `fundamentalRep z q < z` for central positive cofinal `z`. -/
theorem fundamentalRep_lt {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : Group.IsCofinal z) (q : E ⧸ Subgroup.zpowers z) : fundamentalRep z q < z :=
  (fundamentalRep_spec hz hz1 hzc q).2.2

/-- Characterization of `fundamentalRep z q = x`. -/
theorem fundamentalRep_eq_iff {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : Group.IsCofinal z) {q : E ⧸ Subgroup.zpowers z} {x : E} :
    fundamentalRep z q = x ↔ (x : E ⧸ Subgroup.zpowers z) = q ∧ 1 ≤ x ∧ x < z :=
  ⟨by rintro rfl; exact fundamentalRep_spec hz hz1 hzc q,
    fun hx ↦ (existsUnique_fundamentalRep hz hz1 hzc q).unique
      (fundamentalRep_spec hz hz1 hzc q) hx⟩

@[simp, grind =] theorem cofinalFloor_fundamentalRep {z : E} (hz : z ∈ Subgroup.center E)
    (hz1 : 1 < z) (hzc : Group.IsCofinal z) (q : E ⧸ Subgroup.zpowers z) :
    Group.cofinalFloor z (fundamentalRep z q) = 0 :=
  (Group.cofinalFloor_eq_iff hz1 hzc).mpr
    ⟨by simpa using one_le_fundamentalRep hz hz1 hzc q,
      by simpa using fundamentalRep_lt hz hz1 hzc q⟩

/-- Explicit formula for `fundamentalRep z (e : E ⧸ Subgroup.zpowers z)`. -/
theorem fundamentalRep_mk {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : Group.IsCofinal z) (e : E) :
    fundamentalRep z (e : E ⧸ Subgroup.zpowers z) = z ^ (-Group.cofinalFloor z e) * e :=
  (fundamentalRep_eq_iff hz hz1 hzc).mpr (fundamentalRep_candidate hz hz1 hzc e)

@[simp, grind =] theorem fundamentalRep_one {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : Group.IsCofinal z) [(Subgroup.zpowers z).Normal] :
    fundamentalRep z (1 : E ⧸ Subgroup.zpowers z) = 1 :=
  (fundamentalRep_eq_iff hz hz1 hzc).mpr ⟨rfl, le_rfl, hz1⟩

/-- The inhomogeneous circular ordering on `E ⧸ Subgroup.zpowers z` induced by a left-ordered group
`E` and a central positive cofinal element `z`. -/
noncomputable def quotientCircularOrder (z : E) (q₁ q₂ : E ⧸ Subgroup.zpowers z) : ℤ :=
  Group.cofinalFloor z (fundamentalRep z q₁ * fundamentalRep z q₂)

/-- Definitional unfolding of `Order.Circular.quotientCircularOrder`. -/
theorem quotientCircularOrder_def (z : E) (q₁ q₂ : E ⧸ Subgroup.zpowers z) :
    quotientCircularOrder z q₁ q₂ =
      Group.cofinalFloor z (fundamentalRep z q₁ * fundamentalRep z q₂) := rfl

/-- Fundamental cocycle identity `s(q₁) * s(q₂) = z ^ (f q₁ q₂) * s(q₁ * q₂)`. -/
theorem fundamentalRep_mul {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : Group.IsCofinal z) [(Subgroup.zpowers z).Normal] (q₁ q₂ : E ⧸ Subgroup.zpowers z) :
    fundamentalRep z q₁ * fundamentalRep z q₂ =
      z ^ quotientCircularOrder z q₁ q₂ * fundamentalRep z (q₁ * q₂) := by
  have hmk : ((fundamentalRep z q₁ * fundamentalRep z q₂ : E) : E ⧸ Subgroup.zpowers z) =
      q₁ * q₂ := by
    change QuotientGroup.mk' _ (fundamentalRep z q₁ * fundamentalRep z q₂) = q₁ * q₂
    rw [map_mul]
    exact congrArg₂ (· * ·) (mk_fundamentalRep hz hz1 hzc q₁) (mk_fundamentalRep hz hz1 hzc q₂)
  rw [← hmk, fundamentalRep_mk hz hz1 hzc, quotientCircularOrder_def]; group

/-- `quotientCircularOrder z` is an inhomogeneous circular ordering on `E ⧸ Subgroup.zpowers z`. -/
theorem isInhomCircularOrder_quotientCircularOrder {z : E} (hz : z ∈ Subgroup.center E)
    (hz1 : 1 < z) (hzc : Group.IsCofinal z) [(Subgroup.zpowers z).Normal] :
    IsInhomCircularOrder (quotientCircularOrder z) where
  zero_or_one q₁ q₂ := by
    have h := Group.cofinalFloor_mul_sub_eq_zero_or_one hz hz1 hzc
      (fundamentalRep z q₁) (fundamentalRep z q₂)
    rw [cofinalFloor_fundamentalRep hz hz1 hzc, cofinalFloor_fundamentalRep hz hz1 hzc] at h
    simpa only [quotientCircularOrder_def, sub_zero] using h
  mul_inv_eq_one q hq := by
    have hlt1 : 1 < fundamentalRep z q := (one_le_fundamentalRep hz hz1 hzc q).lt_of_ne' fun h ↦
      hq ((mk_fundamentalRep hz hz1 hzc q).symm.trans (by rw [h]; rfl))
    have hlt2 : 1 < fundamentalRep z q⁻¹ := (one_le_fundamentalRep hz hz1 hzc q⁻¹).lt_of_ne'
      fun h ↦ (inv_ne_one.mpr hq) ((mk_fundamentalRep hz hz1 hzc q⁻¹).symm.trans (by rw [h]; rfl))
    have hltz : fundamentalRep z q * fundamentalRep z q⁻¹ < z ^ (2 : ℤ) :=
      calc fundamentalRep z q * fundamentalRep z q⁻¹
          < fundamentalRep z q * z := (mul_lt_mul_iff_left _).mpr (fundamentalRep_lt hz hz1 hzc q⁻¹)
        _ = z * fundamentalRep z q := Subgroup.mem_center_iff.mp hz (fundamentalRep z q)
        _ < z * z := (mul_lt_mul_iff_left z).mpr (fundamentalRep_lt hz hz1 hzc q)
        _ = z ^ (2 : ℤ) := by rw [zpow_two]
    have hmem : fundamentalRep z q * fundamentalRep z q⁻¹ ∈ Subgroup.zpowers z := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' _ (fundamentalRep z q * fundamentalRep z q⁻¹) = 1
      rw [map_mul]; exact (congrArg₂ (· * ·) (mk_fundamentalRep hz hz1 hzc q)
        (mk_fundamentalRep hz hz1 hzc q⁻¹)).trans (mul_inv_cancel q)
    obtain ⟨k, hk⟩ := hmem; dsimp only at hk
    have hk0 : 0 < k := (zpow_lt_zpow_iff_right_of_one_lt hz1).mp
      (by simpa [hk] using one_lt_mul' hlt1 hlt2)
    have hk2 : k < 2 := (zpow_lt_zpow_iff_right_of_one_lt hz1).mp (by simpa [hk] using hltz)
    rw [quotientCircularOrder_def, ← hk, show k = 1 by omega, Group.cofinalFloor_zpow hz1 hzc]
  one_left q := by
    rw [quotientCircularOrder_def, fundamentalRep_one hz hz1 hzc, one_mul,
      cofinalFloor_fundamentalRep hz hz1 hzc]
  one_right q := by
    rw [quotientCircularOrder_def, fundamentalRep_one hz hz1 hzc, mul_one,
      cofinalFloor_fundamentalRep hz hz1 hzc]
  cocycle q₁ q₂ q₃ := by
    set f := quotientCircularOrder z; set s := fundamentalRep z
    have hlhs : (s q₁ * s q₂) * s q₃ = z ^ (f q₁ q₂ + f (q₁ * q₂) q₃) * s (q₁ * q₂ * q₃) := by
      rw [fundamentalRep_mul hz hz1 hzc q₁ q₂, mul_assoc,
        fundamentalRep_mul hz hz1 hzc (q₁ * q₂) q₃, ← mul_assoc, ← zpow_add]
    have hrhs : s q₁ * (s q₂ * s q₃) = z ^ (f q₂ q₃ + f q₁ (q₂ * q₃)) * s (q₁ * q₂ * q₃) := by
      rw [fundamentalRep_mul hz hz1 hzc q₂ q₃, ← mul_assoc,
        mul_zpow_of_mem_center hz (f q₂ q₃) (s q₁), mul_assoc,
        fundamentalRep_mul hz hz1 hzc q₁ (q₂ * q₃), ← mul_assoc, ← zpow_add, mul_assoc]
    have := (zpow_right_strictMono_of_one_lt hz1).injective
      (mul_right_cancel (hlhs.symm.trans ((mul_assoc _ _ _).trans hrhs)))
    omega

/-- **Lift--Quotient Correspondence (group isomorphism).** Every left-ordered group `E` with a
central positive cofinal element `z` is canonically isomorphic as a group to
`CircularExtension (quotientCircularOrder z)`. -/
noncomputable def equivCircularExtensionQuotientMul {z : E} (hz : z ∈ Subgroup.center E)
    (hz1 : 1 < z) (hzc : Group.IsCofinal z) [(Subgroup.zpowers z).Normal] :
    E ≃* CircularExtension (quotientCircularOrder z) where
  toFun e := ⟨Group.cofinalFloor z e, (e : E ⧸ Subgroup.zpowers z)⟩
  invFun x := z ^ x.z * fundamentalRep z x.g
  left_inv e := by dsimp only; rw [fundamentalRep_mk hz hz1 hzc]; group
  right_inv x := by
    ext
    · dsimp only
      rw [Group.cofinalFloor_zpow_mul hz1 hzc, cofinalFloor_fundamentalRep hz hz1 hzc, add_zero]
    · dsimp only; change QuotientGroup.mk' _ (z ^ x.z * fundamentalRep z x.g) = x.g
      have hz1' : QuotientGroup.mk' (Subgroup.zpowers z) (z ^ x.z) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨x.z, rfl⟩
      rw [map_mul, hz1', one_mul]; exact mk_fundamentalRep hz hz1 hzc x.g
  map_mul' e₁ e₂ := by
    ext
    · dsimp only
      have hdecomp (e : E) : e = z ^ Group.cofinalFloor z e *
          fundamentalRep z (e : E ⧸ Subgroup.zpowers z) := by
        rw [fundamentalRep_mk hz hz1 hzc]; group
      have hmul : e₁ * e₂ = z ^ (Group.cofinalFloor z e₁ + Group.cofinalFloor z e₂) *
          (fundamentalRep z (e₁ : E ⧸ Subgroup.zpowers z) *
            fundamentalRep z (e₂ : E ⧸ Subgroup.zpowers z)) := by
        conv_lhs => rw [hdecomp e₁, hdecomp e₂]
        rw [zpow_add, mul_assoc, ← mul_assoc (fundamentalRep z _),
          mul_zpow_of_mem_center hz (Group.cofinalFloor z e₂) _]; group
      rw [hmul, Group.cofinalFloor_zpow_mul hz1 hzc]; rfl
    · exact (QuotientGroup.mk' (Subgroup.zpowers z)).map_mul e₁ e₂

@[simp, grind =] theorem equivCircularExtensionQuotientMul_apply {z : E}
    (hz : z ∈ Subgroup.center E) (hz1 : 1 < z) (hzc : Group.IsCofinal z)
    [(Subgroup.zpowers z).Normal] (e : E) :
    equivCircularExtensionQuotientMul hz hz1 hzc e =
      ⟨Group.cofinalFloor z e, (e : E ⧸ Subgroup.zpowers z)⟩ := rfl

@[simp, grind =] theorem equivCircularExtensionQuotientMul_symm_apply {z : E}
    (hz : z ∈ Subgroup.center E) (hz1 : 1 < z) (hzc : Group.IsCofinal z)
    [(Subgroup.zpowers z).Normal] (x : CircularExtension (quotientCircularOrder z)) :
    (equivCircularExtensionQuotientMul hz hz1 hzc).symm x = z ^ x.z * fundamentalRep z x.g := rfl

theorem equivCircularExtensionQuotientMul_self {z : E}
    (hz : z ∈ Subgroup.center E) (hz1 : 1 < z) (hzc : Group.IsCofinal z)
    [(Subgroup.zpowers z).Normal] :
    equivCircularExtensionQuotientMul hz hz1 hzc z =
      CircularExtension.centralGen (quotientCircularOrder z) := by
  ext
  · exact Group.cofinalFloor_self hz1 hzc
  · exact (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)

@[simp, grind =] theorem equivCircularExtensionQuotientMul_g {z : E}
    (hz : z ∈ Subgroup.center E) (hz1 : 1 < z) (hzc : Group.IsCofinal z)
    [(Subgroup.zpowers z).Normal] (e : E) :
    (equivCircularExtensionQuotientMul hz hz1 hzc e).g = (e : E ⧸ Subgroup.zpowers z) := rfl

/-- **Lift--Quotient Correspondence (order isomorphism).** `equivCircularExtensionQuotientMul` is
an order isomorphism between `E` and `CircularExtension (quotientCircularOrder z)`. -/
noncomputable def equivCircularExtensionQuotientOrder {z : E} (hz : z ∈ Subgroup.center E)
    (hz1 : 1 < z) (hzc : Group.IsCofinal z) [(Subgroup.zpowers z).Normal] :
    E ≃o CircularExtension (quotientCircularOrder z) where
  __ := (equivCircularExtensionQuotientMul hz hz1 hzc).toEquiv
  map_rel_iff' {a b} := by
    have := isInhomCircularOrder_quotientCircularOrder hz hz1 hzc
    set φ := equivCircularExtensionQuotientMul hz hz1 hzc
    have hpos : ∀ e : E, 1 < e ↔ 1 < φ e := fun e ↦ by
      rw [CircularExtension.one_lt_iff]; simp only [φ, equivCircularExtensionQuotientMul_apply]
      constructor
      · intro h1e
        have h0 : 0 ≤ Group.cofinalFloor z e := by
          simpa only [Group.cofinalFloor_one hz1 hzc] using Group.cofinalFloor_mono hz1 hzc h1e.le
        rcases h0.lt_or_eq with hpos | hzero
        · exact Or.inl hpos
        · refine Or.inr ⟨hzero.symm, fun hq ↦ h1e.ne' ?_⟩
          have he : e = z ^ Group.cofinalFloor z e *
              fundamentalRep z (e : E ⧸ Subgroup.zpowers z) := by
            rw [fundamentalRep_mk hz hz1 hzc]; group
          rw [he, ← hzero, hq, zpow_zero, fundamentalRep_one hz hz1 hzc, one_mul]
      · rintro (hpos | ⟨hzero, hne⟩)
        · exact (by simpa only [zpow_zero] using (zpow_lt_zpow_iff_right_of_one_lt hz1).mpr hpos :
            (1 : E) < z ^ Group.cofinalFloor z e).trans_le (Group.zpow_cofinalFloor_le hz1 hzc e)
        · exact (by simpa only [hzero, zpow_zero] using Group.zpow_cofinalFloor_le hz1 hzc e :
            (1 : E) ≤ e).lt_of_ne' fun h1 ↦ hne (by rw [h1]; rfl)
    change φ a ≤ φ b ↔ a ≤ b
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, φ.injective.eq_iff]
    refine or_congr_left ?_
    rw [← lt_inv_mul_iff_lt (a := φ b), ← lt_inv_mul_iff_lt (a := b), ← map_inv, ← map_mul]
    exact (hpos (a⁻¹ * b)).symm

@[simp, grind =] theorem equivCircularExtensionQuotientOrder_apply {z : E}
    (hz : z ∈ Subgroup.center E) (hz1 : 1 < z) (hzc : Group.IsCofinal z)
    [(Subgroup.zpowers z).Normal] (e : E) :
    equivCircularExtensionQuotientOrder hz hz1 hzc e =
      equivCircularExtensionQuotientMul hz hz1 hzc e := rfl

end QuotientCircularOrder

section CircularExtensionQuotientRecovery
variable {G : Type*} [Group G] {f : G → G → ℤ} [hf : IsInhomCircularOrder f]

/-- The subgroup `Subgroup.zpowers (centralGen f)` is normal in `CircularExtension f`. -/
instance CircularExtension.instNormalZpowersCentralGen :
    (Subgroup.zpowers (CircularExtension.centralGen f)).Normal :=
  normal_zpowers_of_mem_center CircularExtension.centralGen_mem_center

/-- Canonical group isomorphism `(CircularExtension f ⧸ ⟨centralGen f⟩) ≃* G`. -/
noncomputable def CircularExtension.quotientEquiv :
    (CircularExtension f ⧸ Subgroup.zpowers (CircularExtension.centralGen f)) ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq CircularExtension.ker_proj_eq_zpowers.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective CircularExtension.proj
      CircularExtension.proj_surjective)

@[simp, grind =] theorem CircularExtension.quotientEquiv_mk (x : CircularExtension f) :
    CircularExtension.quotientEquiv (x : CircularExtension f ⧸
      Subgroup.zpowers (CircularExtension.centralGen f)) = x.g := rfl

@[simp, grind =] theorem CircularExtension.quotientEquiv_symm_apply (g : G) :
    CircularExtension.quotientEquiv.symm g =
      ((⟨0, g⟩ : CircularExtension f) : CircularExtension f ⧸
        Subgroup.zpowers (CircularExtension.centralGen f)) :=
  CircularExtension.quotientEquiv.injective (by simp)

/-- The fundamental representative of `q` in `CircularExtension f` is `⟨0, quotientEquiv q⟩`. -/
theorem CircularExtension.fundamentalRep_centralGen
    (q : CircularExtension f ⧸ Subgroup.zpowers (CircularExtension.centralGen f)) :
    fundamentalRep (CircularExtension.centralGen f) q =
      ⟨0, CircularExtension.quotientEquiv q⟩ := by
  let x : CircularExtension f := ⟨0, CircularExtension.quotientEquiv q⟩
  exact (fundamentalRep_eq_iff CircularExtension.centralGen_mem_center
    CircularExtension.one_lt_centralGen CircularExtension.isCofinal_centralGen).mpr
    ⟨CircularExtension.quotientEquiv.injective rfl,
      by simpa [x] using (CircularExtension.centralGen_zpow_le_and_lt x).1,
      by simpa [x] using (CircularExtension.centralGen_zpow_le_and_lt x).2⟩

/-- **Lift--Quotient Correspondence (converse).** Taking the quotient circular ordering of
`CircularExtension f` by `centralGen f` recovers `f` under `quotientEquiv`. -/
@[simp, grind =] theorem CircularExtension.quotientCircularOrder_centralGen
    (q₁ q₂ : CircularExtension f ⧸ Subgroup.zpowers (CircularExtension.centralGen f)) :
    quotientCircularOrder (CircularExtension.centralGen f) q₁ q₂ =
      f (CircularExtension.quotientEquiv q₁) (CircularExtension.quotientEquiv q₂) := by
  rw [quotientCircularOrder_def, CircularExtension.fundamentalRep_centralGen,
    CircularExtension.fundamentalRep_centralGen, CircularExtension.cofinalFloor_centralGen]; simp

end CircularExtensionQuotientRecovery
end Order.Circular

attribute [local instance] LinearOrder.toCircularOrder in
/-- Every left-orderable group is circularly orderable. -/
theorem Group.IsLeftOrderable.isCircularlyOrderable {G : Type*} [Group G]
    (hG : Group.IsLeftOrderable G) : Order.Circular.IsCircularlyOrderable G := by
  obtain ⟨l, hL⟩ := hG; let _ := l; have _ := hL
  have hinv : Order.Circular.IsLeftInvariantCircularOrder (Order.Circular.circularOrderCocycle G) :=
    Order.Circular.isLeftInvariantCircularOrder_circularOrderCocycle_iff.mpr fun h x y z ↦ by
      simp only [sbtw_iff, mul_lt_mul_iff_left]
  exact ⟨_, hinv.isInhomCircularOrder_ofHom⟩

/-! ### Concrete (under standard Lean axioms) examples and sharpness witnesses -/

namespace Order.Circular

/-- The unique inhomogeneous circular ordering on `ℤˣ ≅ ℤ/2ℤ`, taking value `1` on `(-1, -1)` and
`0` elsewhere. -/
def unitsIntCircularOrder (a b : ℤˣ) : ℤ := if a = -1 ∧ b = -1 then 1 else 0

/-- Definitional unfolding of `Order.Circular.unitsIntCircularOrder`. -/
theorem unitsIntCircularOrder_def (a b : ℤˣ) :
    unitsIntCircularOrder a b = if a = -1 ∧ b = -1 then 1 else 0 := rfl

/-- `unitsIntCircularOrder` is an inhomogeneous circular ordering on `ℤˣ`. -/
instance instIsInhomCircularOrderUnitsInt : IsInhomCircularOrder unitsIntCircularOrder where
  zero_or_one a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      decide
  mul_inv_eq_one g hg := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact absurd rfl hg
    · decide
  one_left g := by rcases Int.units_eq_one_or g with rfl | rfl <;> decide
  one_right g := by rcases Int.units_eq_one_or g with rfl | rfl <;> decide
  cocycle a b c := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or c with rfl | rfl <;> decide

/-- Positive witness: `ℤˣ` is circularly orderable (even though `¬ Group.IsLeftOrderable ℤˣ`). -/
theorem isCircularlyOrderable_units_int : IsCircularlyOrderable ℤˣ :=
  ⟨unitsIntCircularOrder, instIsInhomCircularOrderUnitsInt⟩

/-- Negative witness: the constant zero function is not an inhomogeneous circular ordering on `ℤˣ`.
-/
theorem not_isInhomCircularOrder_zero_units_int :
    ¬ IsInhomCircularOrder (fun _ _ : ℤˣ ↦ (0 : ℤ)) := fun h ↦ by
  have := h.mul_inv_eq_one (-1) (by decide); omega

/-- The non-split central extension `CircularExtension unitsIntCircularOrder` of `ℤˣ` by `ℤ` is
isomorphic as a group to `Multiplicative ℤ`, sending `⟨k, 1⟩ ↦ 2k` and `⟨k, -1⟩ ↦ 2k + 1`. -/
def unitsIntCircularExtensionEquivMul :
    CircularExtension unitsIntCircularOrder ≃* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (2 * x.z + if x.g = 1 then 0 else 1)
  invFun n := ⟨n.toAdd / 2, if n.toAdd % 2 = 0 then 1 else -1⟩
  left_inv x := by rcases Int.units_eq_one_or x.g with hg | hg <;> ext <;> simp [hg] ; omega
  right_inv n := by
    apply Multiplicative.toAdd.injective; dsimp only
    by_cases h : n.toAdd % 2 = 0
    · simp [h]; omega
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [h, hne]; omega
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    rcases Int.units_eq_one_or x.g with hx | hx <;> rcases Int.units_eq_one_or y.g with hy | hy <;>
      simp [hx, hy, unitsIntCircularOrder_def] <;> omega

/-- The trivial inhomogeneous circular ordering on `PUnit`. -/
instance instIsInhomCircularOrderPUnit : IsInhomCircularOrder (fun _ _ : PUnit ↦ (0 : ℤ)) where
  zero_or_one _ _ := Or.inl rfl; mul_inv_eq_one _ h := absurd rfl h
  one_left _ := rfl; one_right _ := rfl; cocycle _ _ _ := rfl

/-- The central extension of `PUnit` by `ℤ` is canonically isomorphic to `Multiplicative ℤ`. -/
def punitCircularExtensionEquivMul :
    CircularExtension (fun _ _ : PUnit ↦ (0 : ℤ)) ≃* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.z
  invFun k := ⟨k.toAdd, PUnit.unit⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_mul' _ _ := by simp [ofAdd_add]

end Order.Circular
