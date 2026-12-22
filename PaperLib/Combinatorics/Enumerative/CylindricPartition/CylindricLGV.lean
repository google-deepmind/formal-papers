module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.Basic
public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Cylindric Lindström--Gessel--Viennot Geometry and Sign-Reversing Involution

Combinatorial geometry and sign-reversing tail-swapping involution for the Gessel--Krattenthaler
cylindric Lindström--Gessel--Viennot (LGV) determinant theorem.

## Main declarations

- `PaperLib.CylindricPartition.qBinomZ`, `PaperLib.CylindricPartition.zeroSumBox`,
  `PaperLib.CylindricPartition.winding_bound_of_nonneg`: integer-indexed Gaussian $q$-binomial
  coefficient, zero-sum winding box $[-B, B]^r$, and uniform support bound $|k_i| \le N$.
- `PaperLib.CylindricPartition.cylStart`, `PaperLib.CylindricPartition.cylEnd`,
  `PaperLib.CylindricPartition.cylPeriod`, `PaperLib.CylindricPartition.cylPotential`,
  `PaperLib.CylindricPartition.cylKey`: cylinder geometry and the period-invariant strictly
  increasing potential $(x, y) \mapsto r x + (d + r) y$.
- `PaperLib.CylindricPartition.CylConfig`, `PaperLib.CylindricPartition.CylConfig.ext_steps`,
  `PaperLib.CylindricPartition.cylConfigWeight`,
  `PaperLib.CylindricPartition.IsCylNonIntersecting`: signed cylindric path configurations,
  extensionality, and cylindrical non-intersection.
- `PaperLib.CylindricPartition.cylInvolution`,
  `PaperLib.CylindricPartition.cylInvolution_involutive`,
  `PaperLib.CylindricPartition.cylInvolution_weight`,
  `PaperLib.CylindricPartition.cylInvolution_sign_of_not_nonIntersecting`: weight-preserving,
  sign-reversing involution on intersecting configurations via tail-swapping at the
  lexicographically smallest colliding cylinder vertex class.
- `PaperLib.CylindricPartition.fixedConfig_eq_zero_id`: every cylindrically non-intersecting
  configuration necessarily has trivial winding $k = 0$ and identity permutation $\sigma = 1$.
- `PaperLib.CylindricPartition.exists_isCylNonIntersecting_rank2`,
  `PaperLib.CylindricPartition.exists_not_isCylNonIntersecting_rank2`: concrete positive and
  negative witnesses for `IsCylNonIntersecting` on rank $r = 2$.
-/

public section

namespace PaperLib.CylindricPartition

/-! ### Integer-Indexed $q$-Binomial Coefficient and Winding Box -/

section QBinomAndBox

/-- Integer-indexed Gaussian $q$-binomial coefficient: `QAnalogue.qBinom q a.toNat b.toNat` when
`0 ≤ a` and `0 ≤ b`, and `0` otherwise. -/
@[expose] def qBinomZ {R : Type*} [CommRing R] (q : R) (a b : ℤ) : R :=
  if 0 ≤ a ∧ 0 ≤ b then QAnalogue.qBinom q a.toNat b.toNat else 0

theorem qBinomZ_def {R : Type*} [CommRing R] (q : R) (a b : ℤ) :
    qBinomZ q a b = if 0 ≤ a ∧ 0 ≤ b then QAnalogue.qBinom q a.toNat b.toNat else 0 := rfl

@[simp, grind =] theorem qBinomZ_of_nonneg {R : Type*} [CommRing R] (q : R) {a b : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : qBinomZ q a b = QAnalogue.qBinom q a.toNat b.toNat := by
  rw [qBinomZ_def, ite_eq_left ⟨ha, hb⟩]

/-- `qBinomZ q a b = 0` whenever the upper index `a` is negative. -/
theorem qBinomZ_of_neg_left {R : Type*} [CommRing R] (q : R) {a b : ℤ} (ha : a < 0) :
    qBinomZ q a b = 0 := by rw [qBinomZ_def, ite_eq_right (fun h ↦ by omega)]

/-- `qBinomZ q a b = 0` whenever the lower index `b` is negative. -/
theorem qBinomZ_of_neg_right {R : Type*} [CommRing R] (q : R) {a b : ℤ} (hb : b < 0) :
    qBinomZ q a b = 0 := by rw [qBinomZ_def, ite_eq_right (fun h ↦ by omega)]

/-- `qBinomZ q a b = 0` whenever `a < b`. -/
theorem qBinomZ_of_lt {R : Type*} [CommRing R] (q : R) {a b : ℤ} (h : a < b) :
    qBinomZ q a b = 0 := by
  rw [qBinomZ_def]; split_ifs with hab <;> [exact QAnalogue.qBinom_eq_zero_of_lt q (by omega); rfl]

private theorem two_mul_choose2 (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Int.mul_ediv_cancel' ⟨k * (k + k - 1), by ring⟩
  · exact Int.mul_ediv_cancel' ⟨(2 * k + 1) * k, by ring⟩

/-- Finite set of zero-sum winding vectors `k : Fin r → ℤ` with every coordinate in `[-B, B]`. -/
@[expose] def zeroSumBox (r : ℕ) (B : ℤ) : Finset (Fin r → ℤ) :=
  (Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc (-B) B)).filter (fun k ↦ ∑ i : Fin r, k i = 0)

theorem zeroSumBox_def (r : ℕ) (B : ℤ) :
    zeroSumBox r B = (Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc (-B) B)).filter
      (fun k ↦ ∑ i : Fin r, k i = 0) := rfl

@[simp, grind =] theorem mem_zeroSumBox {r : ℕ} {B : ℤ} {k : Fin r → ℤ} :
    k ∈ zeroSumBox r B ↔ (∀ i : Fin r, -B ≤ k i ∧ k i ≤ B) ∧ ∑ i : Fin r, k i = 0 := by
  simp [zeroSumBox_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Monotonicity of `zeroSumBox r B` in the box bound `B`. -/
theorem zeroSumBox_mono {r : ℕ} {B₁ B₂ : ℤ} (h : B₁ ≤ B₂) :
    zeroSumBox r B₁ ⊆ zeroSumBox r B₂ := fun _ hk ↦ by
  rw [mem_zeroSumBox] at hk ⊢
  exact ⟨fun i ↦ ⟨by have := (hk.1 i).1; omega, by have := (hk.1 i).2; omega⟩, hk.2⟩

/-- Any zero-sum vector `k : Fin r → ℤ` admitting a permutation `σ` with
`N + r * k i + i - σ i ≥ 0` for all `i` satisfies `-N ≤ k i ≤ N` for every `i`. -/
theorem winding_bound_of_nonneg {r : ℕ} [NeZero r] {N : ℕ} {k : Fin r → ℤ}
    (hsum : ∑ i : Fin r, k i = 0) {σ : Equiv.Perm (Fin r)}
    (hdy : ∀ i : Fin r, 0 ≤ (N : ℤ) + (r : ℤ) * k i + (i.val : ℤ) - ((σ i).val : ℤ)) :
    ∀ i : Fin r, -(N : ℤ) ≤ k i ∧ k i ≤ (N : ℤ) := by
  have hr : 0 < r := NeZero.pos r
  have hsum_val : ∑ i : Fin r, ((σ i).val : ℤ) = ∑ i : Fin r, (i.val : ℤ) :=
    Fintype.sum_equiv σ (fun i ↦ ((σ i).val : ℤ)) (fun i ↦ (i.val : ℤ)) (fun _ ↦ rfl)
  intro j; refine ⟨by have := hdy j; have := j.isLt; have := (σ j).isLt; nlinarith, ?_⟩
  have hsum_erase := Finset.sum_nonneg (s := Finset.univ.erase j) fun i _ ↦ hdy i
  have hfull : ∑ i : Fin r, ((N : ℤ) + (r : ℤ) * k i + (i.val : ℤ) - ((σ i).val : ℤ)) =
      (r : ℤ) * (N : ℤ) := by
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hsum_val]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin r ↦ (N : ℤ) + (r : ℤ) * k i + (i.val : ℤ) - ((σ i).val : ℤ)) (Finset.mem_univ j)
  have := j.isLt; have := (σ j).isLt; nlinarith

end QBinomAndBox

/-! ### Cylinder Geometry, Period-Invariant Potential, and Path Configurations -/

section CylDefs

variable {r : ℕ}

/-- Base starting point `A_i = (i, -i)` of the `i`-th lattice path. -/
@[expose] def cylStart (i : Fin r) : ℤ × ℤ := ((i.val : ℤ), -(i.val : ℤ))

theorem cylStart_def (i : Fin r) : cylStart i = ((i.val : ℤ), -(i.val : ℤ)) := rfl

/-- Base ending point `E_j = (L - ν_j + j, N - j)` of the `j`-th lattice path. -/
@[expose] def cylEnd (c : Fin r → ℕ) (N L : ℕ) (j : Fin r) : ℤ × ℤ :=
  ((L : ℤ) - (profileTail c j : ℤ) + (j.val : ℤ), (N : ℤ) - (j.val : ℤ))

theorem cylEnd_def (c : Fin r → ℕ) (N L : ℕ) (j : Fin r) :
    cylEnd c N L j = ((L : ℤ) - (profileTail c j : ℤ) + (j.val : ℤ), (N : ℤ) - (j.val : ℤ)) := rfl

/-- Cylinder period vector `v = (d + r, -r)` where `d = profileSum c`. -/
@[expose] def cylPeriod (c : Fin r → ℕ) : ℤ × ℤ := (((profileSum c + r : ℕ) : ℤ), -(r : ℤ))

theorem cylPeriod_def (c : Fin r → ℕ) :
    cylPeriod c = (((profileSum c + r : ℕ) : ℤ), -(r : ℤ)) := rfl

/-- Shifted starting point `A_i + m * v`. -/
@[expose] def cylShiftStart (c : Fin r → ℕ) (i : Fin r) (m : ℤ) : ℤ × ℤ :=
  ((i.val : ℤ) + m * (cylPeriod c).1, -(i.val : ℤ) + m * (cylPeriod c).2)

theorem cylShiftStart_def (c : Fin r → ℕ) (i : Fin r) (m : ℤ) :
    cylShiftStart c i m =
      ((i.val : ℤ) + m * (cylPeriod c).1, -(i.val : ℤ) + m * (cylPeriod c).2) := rfl

/-- Shifted ending point `E_j + m * v`. -/
@[expose] def cylShiftEnd (c : Fin r → ℕ) (N L : ℕ) (j : Fin r) (m : ℤ) : ℤ × ℤ :=
  ((cylEnd c N L j).1 + m * (cylPeriod c).1, (cylEnd c N L j).2 + m * (cylPeriod c).2)

theorem cylShiftEnd_def (c : Fin r → ℕ) (N L : ℕ) (j : Fin r) (m : ℤ) :
    cylShiftEnd c N L j m =
      ((cylEnd c N L j).1 + m * (cylPeriod c).1, (cylEnd c N L j).2 + m * (cylPeriod c).2) := rfl

/-- Period-invariant linear potential `r * x + (d + r) * y`, strictly increasing along every
East--North lattice path and invariant under translation by `cylPeriod c`. -/
@[expose] def cylPotential (c : Fin r → ℕ) (p : ℤ × ℤ) : ℤ :=
  (r : ℤ) * p.1 + ((profileSum c + r : ℕ) : ℤ) * p.2

theorem cylPotential_def (c : Fin r → ℕ) (p : ℤ × ℤ) :
    cylPotential c p = (r : ℤ) * p.1 + ((profileSum c + r : ℕ) : ℤ) * p.2 := rfl

/-- Canonical cylinder vertex class key `(cylPotential c p, p.2 % r)`. -/
@[expose] def cylKey (c : Fin r → ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (cylPotential c p, p.2 % (r : ℤ))

theorem cylKey_def (c : Fin r → ℕ) (p : ℤ × ℤ) :
    cylKey c p = (cylPotential c p, p.2 % (r : ℤ)) := rfl

/-- Invariance of `cylPotential c` under integer shifts by `cylPeriod c`. -/
theorem cylPotential_add_mul_period (c : Fin r → ℕ) (p : ℤ × ℤ) (m : ℤ) :
    cylPotential c (p.1 + m * (cylPeriod c).1, p.2 + m * (cylPeriod c).2) = cylPotential c p := by
  simp only [cylPotential_def, cylPeriod_def]; ring

/-- Invariance of `cylKey c` under integer shifts by `cylPeriod c`. -/
theorem cylKey_add_mul_period (c : Fin r → ℕ) (p : ℤ × ℤ) (m : ℤ) :
    cylKey c (p.1 + m * (cylPeriod c).1, p.2 + m * (cylPeriod c).2) = cylKey c p := by
  ext
  · exact cylPotential_add_mul_period c p m
  · simp only [cylKey_def, cylPeriod_def, show p.2 + m * -(r : ℤ) = p.2 + (r : ℤ) * (-m) by ring,
      Int.add_mul_emod_self_left]

/-- Quadratic winding correction `Φ(k) = ∑_i (r(d+r) * C(k_i, 2) + r * i * k_i)`. -/
@[expose] def windingPhi (c : Fin r → ℕ) (k : Fin r → ℤ) : ℤ :=
  ∑ i : Fin r,
    ((r : ℤ) * ((profileSum c + r : ℕ) : ℤ) * (k i * (k i - 1) / 2) + (r : ℤ) * (i.val : ℤ) * k i)

theorem windingPhi_def (c : Fin r → ℕ) (k : Fin r → ℤ) :
    windingPhi c k = ∑ i : Fin r,
      ((r : ℤ) * ((profileSum c + r : ℕ) : ℤ) * (k i * (k i - 1) / 2) +
        (r : ℤ) * (i.val : ℤ) * k i) := rfl

@[simp, grind =] theorem windingPhi_zero (c : Fin r → ℕ) :
    windingPhi c (fun _ ↦ 0) = 0 := by simp [windingPhi_def]

/-- A cylindric lattice-path configuration `(k, σ, paths)` for profile `c` and bounds `(N, L)`. -/
structure CylConfig (c : Fin r → ℕ) (N L : ℕ) where
  /-- Zero-sum winding vector `k : Fin r → ℤ`. -/
  k : Fin r → ℤ
  /-- Zero-sum condition `∑ i, k i = 0`. -/
  k_sum : ∑ i : Fin r, k i = 0
  /-- Endpoint permutation `σ ∈ S_r`. -/
  perm : Equiv.Perm (Fin r)
  /-- East--North lattice paths `P_i` from `A_i + k_i * v` to `E_{σ i}`. -/
  paths : ∀ i : Fin r, LatticePath (cylShiftStart c i (k i)) (cylEnd c N L (perm i))

/-- Two cylindric path configurations are equal if they have the same winding vector `k`,
permutation `perm`, and step lists `(paths i).steps` for every row `i`. -/
theorem CylConfig.ext_steps {c : Fin r → ℕ} {N L : ℕ} {cfg₁ cfg₂ : CylConfig c N L}
    (hk : cfg₁.k = cfg₂.k) (hp : cfg₁.perm = cfg₂.perm)
    (hs : ∀ i : Fin r, (cfg₁.paths i).steps = (cfg₂.paths i).steps) : cfg₁ = cfg₂ := by
  rcases cfg₁ with ⟨k₁, _, p₁, ps₁⟩; rcases cfg₂ with ⟨k₂, _, p₂, ps₂⟩
  dsimp only at hk hp hs; subst hk; subst hp; congr 1; funext i; exact LatticePath.ext (hs i)

/-- Total cylindric weight of a configuration `cfg`, normalized so that for `k = 0`, `σ = 1` it
equals the partition size `|Λ|`. -/
@[expose] def cylConfigWeight {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) : ℤ :=
  (∑ i : Fin r, eastHeightSum (cylShiftStart c i (cfg.k i)) (cfg.paths i).steps) -
    windingPhi c cfg.k + ∑ i : Fin r, (i.val : ℤ) * ((L : ℤ) - (profileTail c i : ℤ))

theorem cylConfigWeight_def {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) :
    cylConfigWeight cfg =
      (∑ i : Fin r, eastHeightSum (cylShiftStart c i (cfg.k i)) (cfg.paths i).steps) -
        windingPhi c cfg.k + ∑ i : Fin r, (i.val : ℤ) * ((L : ℤ) - (profileTail c i : ℤ)) := rfl

/-- Cylinder key set visited by path `i` of `cfg`. -/
@[expose] def pathKeys {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) (i : Fin r) :
    Finset (ℤ × ℤ) :=
  (cfg.paths i).vertices.image (cylKey c)

theorem pathKeys_def {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) (i : Fin r) :
    pathKeys cfg i = (cfg.paths i).vertices.image (cylKey c) := rfl

@[simp, grind =] theorem mem_pathKeys {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) (i : Fin r)
    (key : ℤ × ℤ) :
    key ∈ pathKeys cfg i ↔
      ∃ t ≤ (cfg.paths i).steps.length, cylKey c ((cfg.paths i).vertex t) = key := by
  simp only [pathKeys_def, Finset.mem_image, LatticePath.mem_vertices]
  exact ⟨fun ⟨_, ⟨t, ht, h1⟩, h2⟩ ↦ ⟨t, ht, h1 ▸ h2⟩, fun ⟨t, ht, h⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, h⟩⟩

/-- Finite set of all cylinder vertex classes visited by at least two distinct paths of `cfg`. -/
@[expose] def collisionKeys {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) :
    Finset (ℤ × ℤ) :=
  (Finset.univ.biUnion (pathKeys cfg)).filter fun key ↦
    2 ≤ (Finset.univ.filter fun i : Fin r ↦ key ∈ pathKeys cfg i).card

theorem collisionKeys_def {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) :
    collisionKeys cfg = (Finset.univ.biUnion (pathKeys cfg)).filter fun key ↦
      2 ≤ (Finset.univ.filter fun i : Fin r ↦ key ∈ pathKeys cfg i).card := rfl

/-- A configuration is cylindrically non-intersecting iff it has no colliding cylinder keys. -/
@[expose] def IsCylNonIntersecting {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) : Prop :=
  collisionKeys cfg = ∅

theorem isCylNonIntersecting_def {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) :
    IsCylNonIntersecting cfg ↔ collisionKeys cfg = ∅ := Iff.rfl

/-- Pairwise `cylKey` disjointness characterization of `IsCylNonIntersecting`. -/
theorem isCylNonIntersecting_iff {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) :
    IsCylNonIntersecting cfg ↔
      ∀ i j : Fin r, i ≠ j → ∀ p ∈ (cfg.paths i).vertices, ∀ q ∈ (cfg.paths j).vertices,
        cylKey c p ≠ cylKey c q := by
  simp only [isCylNonIntersecting_def, collisionKeys_def, Finset.eq_empty_iff_forall_notMem,
    Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, not_and, not_le]
  refine ⟨fun h i j hij p hp q hq heq ↦ ?_, fun h key ⟨i, hi⟩ ↦ ?_⟩
  · have hk_i : cylKey c p ∈ pathKeys cfg i := Finset.mem_image_of_mem _ hp
    have hk_j : cylKey c p ∈ pathKeys cfg j := heq ▸ Finset.mem_image_of_mem _ hq
    have hlt := h (cylKey c p) ⟨i, hk_i⟩
    have hcard := Finset.card_le_card (s := ({i, j} : Finset (Fin r)))
      (t := Finset.univ.filter fun a : Fin r ↦ cylKey c p ∈ pathKeys cfg a) fun a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ha with rfl | rfl <;> assumption
    rw [Finset.card_pair hij] at hcard; omega
  · by_contra hge; push Not at hge
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega :
      1 < (Finset.univ.filter fun a : Fin r ↦ key ∈ pathKeys cfg a).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathKeys_def, Finset.mem_image]
      at ha hb
    rcases ha with ⟨p, hp, rfl⟩; rcases hb with ⟨q, hq, hqeq⟩; exact h a b hab p hp q hq hqeq.symm

end CylDefs

section CylGeometry

variable {r : ℕ} [NeZero r]

/-- Exact characterization of equal cylinder keys: `cylKey c p₁ = cylKey c p₂` if and only if
`p₁ - p₂ = m * cylPeriod c` for an integer `m`. -/
theorem cylKey_eq_iff (c : Fin r → ℕ) (p₁ p₂ : ℤ × ℤ) :
    cylKey c p₁ = cylKey c p₂ ↔
      ∃ m : ℤ, p₁.1 = p₂.1 + m * (cylPeriod c).1 ∧ p₁.2 = p₂.2 + m * (cylPeriod c).2 := by
  refine ⟨fun h ↦ ?_, fun ⟨m, h1, h2⟩ ↦ by
    rw [show p₁ = (p₂.1 + m * (cylPeriod c).1, p₂.2 + m * (cylPeriod c).2) from Prod.ext h1 h2,
      cylKey_add_mul_period]⟩
  have hpot : cylPotential c p₁ = cylPotential c p₂ := congrArg Prod.fst h
  have hmod : p₁.2 % (r : ℤ) = p₂.2 % (r : ℤ) := congrArg Prod.snd h
  obtain ⟨m, hm⟩ := Int.dvd_iff_emod_eq_zero.mpr (show (p₂.2 - p₁.2) % (r : ℤ) = 0 by
    rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  refine ⟨m, ?_, by simp only [cylPeriod_def]; linarith⟩
  simp only [cylPotential_def] at hpot; simp only [cylPeriod_def]
  have hmul : (r : ℤ) * (p₁.1 - (p₂.1 + m * ((profileSum c + r : ℕ) : ℤ))) = 0 := by
    rw [show p₁.2 = p₂.2 - (r : ℤ) * m by linarith] at hpot; linarith
  linarith [(mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne r))]

/-- No East--North lattice path visits two distinct vertices with the same `cylPotential`. -/
theorem cylPotential_strictMono {c : Fin r → ℕ} {A E : ℤ × ℤ} (P : LatticePath A E)
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ ≤ P.steps.length) :
    cylPotential c (P.vertex k₁) < cylPotential c (P.vertex k₂) :=
  P.potential_strictMono (Nat.cast_pos.mpr (NeZero.pos r))
    (Nat.cast_pos.mpr (Nat.add_pos_right _ (NeZero.pos r))) h12 hk₂

/-- Any two vertices on the same lattice path with equal `cylKey` occur at the same step index. -/
theorem eq_of_cylKey_eq_on_path {c : Fin r → ℕ} {A E : ℤ × ℤ} (P : LatticePath A E)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ P.steps.length) (hk₂ : k₂ ≤ P.steps.length)
    (heq : cylKey c (P.vertex k₁) = cylKey c (P.vertex k₂)) : k₁ = k₂ := by
  have hpot : cylPotential c (P.vertex k₁) = cylPotential c (P.vertex k₂) := congrArg Prod.fst heq
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact False.elim ((ne_of_lt (cylPotential_strictMono P h hk₂)) hpot)
  · rfl
  · exact False.elim ((ne_of_gt (cylPotential_strictMono P h hk₁)) hpot)

/-- Starting points `A_i + m * v` strictly move SE in the lexicographic order `(m, i)`. -/
theorem cylShiftStart_strict_SE (c : Fin r → ℕ) {i₁ i₂ : Fin r} {m₁ m₂ : ℤ}
    (hlt : m₁ < m₂ ∨ (m₁ = m₂ ∧ i₁.val < i₂.val)) :
    (cylShiftStart c i₁ m₁).1 < (cylShiftStart c i₂ m₂).1 ∧
      (cylShiftStart c i₂ m₂).2 < (cylShiftStart c i₁ m₁).2 := by
  simp only [cylShiftStart_def, cylPeriod_def]
  have hi1 := Nat.cast_lt (α := ℤ).mpr i₁.isLt; have _hi2 := Nat.cast_lt (α := ℤ).mpr i₂.isLt
  have _hr : (0 : ℤ) < (r : ℤ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hd : ((profileSum c + r : ℕ) : ℤ) ≥ (r : ℤ) := by push_cast; omega
  rcases hlt with hm | ⟨rfl, hi⟩ <;> constructor <;> [nlinarith; nlinarith; omega; omega]

/-- Ending points `E_j + m * v` strictly move SE in the lexicographic order `(m, j)`. -/
theorem cylShiftEnd_strict_SE (c : Fin r → ℕ) (N L : ℕ) {j₁ j₂ : Fin r} {m₁ m₂ : ℤ}
    (hlt : m₁ < m₂ ∨ (m₁ = m₂ ∧ j₁.val < j₂.val)) :
    (cylShiftEnd c N L j₁ m₁).1 < (cylShiftEnd c N L j₂ m₂).1 ∧
      (cylShiftEnd c N L j₂ m₂).2 < (cylShiftEnd c N L j₁ m₁).2 := by
  simp only [cylShiftEnd_def, cylEnd_def, cylPeriod_def]
  have hj1 := Nat.cast_lt (α := ℤ).mpr j₁.isLt; have _hj2 := Nat.cast_lt (α := ℤ).mpr j₂.isLt
  have _hr : (0 : ℤ) < (r : ℤ) := Nat.cast_pos.mpr (NeZero.pos r)
  have _hnu1 := Nat.cast_le (α := ℤ).mpr (profileTail_le_profileSum c j₁)
  have hnu2 := Nat.cast_le (α := ℤ).mpr (profileTail_le_profileSum c j₂)
  have hd : ((profileSum c + r : ℕ) : ℤ) = (profileSum c : ℤ) + (r : ℤ) := by push_cast; rfl
  rcases hlt with hm | ⟨rfl, hj⟩
  · constructor <;> nlinarith
  · have := profileTail_antitone c (le_of_lt hj); constructor <;> omega

/-- Every `CylConfig` automatically has `|k i| ≤ N` for all `i : Fin r`. -/
theorem CylConfig.k_mem_zeroSumBox {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) :
    cfg.k ∈ zeroSumBox r (N : ℤ) :=
  mem_zeroSumBox.mpr ⟨winding_bound_of_nonneg cfg.k_sum (σ := cfg.perm) fun i ↦ by
    have hle := (cfg.paths i).snd_le
    simp only [cylShiftStart_def, cylEnd_def, cylPeriod_def] at hle; linarith, cfg.k_sum⟩

/-- Equivalent translation formulation of cylindrical non-intersection: for all `i, j` and `m : ℤ`
with `(i, 0) ≠ (j, m)`, `P_i` and `P_j + m * v` share no vertices. -/
theorem isCylNonIntersecting_iff_disjoint_translate {c : Fin r → ℕ} {N L : ℕ}
    (cfg : CylConfig c N L) :
    IsCylNonIntersecting cfg ↔
      ∀ (i j : Fin r) (m : ℤ), (i ≠ j ∨ m ≠ 0) →
        ∀ p : ℤ × ℤ, p ∈ (cfg.paths i).vertices →
          p ∉ ((cfg.paths j).translate (m * (cylPeriod c).1, m * (cylPeriod c).2)).vertices := by
  rw [isCylNonIntersecting_iff]
  refine ⟨fun h i j m him p hp hq ↦ ?_, fun h i j hij p hp q hq hkey ↦ ?_⟩
  · rw [LatticePath.mem_vertices_translate] at hq
    have hkey : cylKey c p = cylKey c (p.1 - m * (cylPeriod c).1, p.2 - m * (cylPeriod c).2) :=
      (cylKey_eq_iff c _ _).mpr ⟨m, by ring, by ring⟩
    rcases him with hij | hm
    · exact h i j hij p hp _ hq hkey
    · by_cases hij : i = j
      · subst hij; rw [LatticePath.mem_vertices] at hp hq
        rcases hp with ⟨t₁, ht₁, rfl⟩; rcases hq with ⟨t₂, ht₂, hEq⟩
        obtain rfl := eq_of_cylKey_eq_on_path (cfg.paths i) ht₁ ht₂ (hEq ▸ hkey)
        have h2 := congrArg Prod.snd hEq; simp only [cylPeriod_def] at h2
        exact hm ((mul_eq_zero.mp (by linarith : m * (r : ℤ) = 0)).resolve_right
          (Nat.cast_ne_zero.mpr (NeZero.ne r)))
      · exact h i j hij p hp _ hq hkey
  · rcases (cylKey_eq_iff c p q).mp hkey with ⟨m, h1, h2⟩
    refine h i j m (Or.inl hij) p hp ?_
    rwa [LatticePath.mem_vertices_translate, show (p.1 - m * (cylPeriod c).1,
      p.2 - m * (cylPeriod c).2) = q by ext <;> linarith]

end CylGeometry

/-! ### Sign-Reversing Involution on Intersecting Configurations -/

section Involution

variable {r : ℕ}

private theorem sum_sub_sum_of_eq_off_pair {F' F : Fin r → ℤ} {a b : Fin r} (hab : a ≠ b)
    (hrest : ∀ i : Fin r, i ≠ a → i ≠ b → F' i = F i) :
    (∑ i : Fin r, F' i) - (∑ i : Fin r, F i) = (F' a + F' b) - (F a + F b) := by
  have hb' := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h1 := Finset.add_sum_erase Finset.univ F' (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) F' hb'
  have g1 := Finset.add_sum_erase Finset.univ F (Finset.mem_univ a)
  have g2 := Finset.add_sum_erase (Finset.univ.erase a) F hb'
  have heq := Finset.sum_congr (s₁ := (Finset.univ.erase a).erase b) rfl fun i hi ↦
    hrest i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  linarith

/-- Extract the unique cylinder period shift `m` between two vertices sharing a `cylKey`. -/
theorem shift_spec_of_cylKey_eq [NeZero r] {c : Fin r → ℕ} {p₁ p₂ : ℤ × ℤ}
    (hkey : cylKey c p₁ = cylKey c p₂) :
    let m : ℤ := (p₂.2 - p₁.2) / (r : ℤ)
    p₁.1 = p₂.1 + m * (cylPeriod c).1 ∧ p₁.2 = p₂.2 + m * (cylPeriod c).2 := by
  rcases (cylKey_eq_iff c p₁ p₂).mp hkey with ⟨m', h1, h2⟩
  dsimp only; rw [show p₂.2 - p₁.2 = m' * (r : ℤ) by rw [h2]; simp only [cylPeriod_def]; ring,
    Int.mul_ediv_cancel _ (Nat.cast_ne_zero.mpr (NeZero.ne r))]
  exact ⟨h1, h2⟩

/-- Shifting the winding index of `cylShiftStart` by `δ` shifts `endPoint` by `δ * cylPeriod c`. -/
theorem endPoint_cylShiftStart_add {c : Fin r → ℕ} (i : Fin r) (k δ : ℤ) (s : List Bool) :
    endPoint (cylShiftStart c i (k + δ)) s =
      ((endPoint (cylShiftStart c i k) s).1 + δ * (cylPeriod c).1,
       (endPoint (cylShiftStart c i k) s).2 + δ * (cylPeriod c).2) := by
  rw [show cylShiftStart c i (k + δ) = ((cylShiftStart c i k).1 + δ * (cylPeriod c).1,
      (cylShiftStart c i k).2 + δ * (cylPeriod c).2) by ext <;> simp [cylShiftStart_def] <;> ring,
    endPoint_translate (cylShiftStart c i k) (δ * (cylPeriod c).1, δ * (cylPeriod c).2) s]

/-- Shifting the winding index of `cylShiftStart` by `δ` shifts `eastHeightSum` by
`δ * (cylPeriod c).2 * s.count false`. -/
theorem eastHeightSum_cylShiftStart_add {c : Fin r → ℕ} (i : Fin r) (k δ : ℤ) (s : List Bool) :
    eastHeightSum (cylShiftStart c i (k + δ)) s =
      eastHeightSum (cylShiftStart c i k) s + δ * (cylPeriod c).2 * (s.count false : ℤ) := by
  rw [show cylShiftStart c i (k + δ) = ((cylShiftStart c i k).1 + δ * (cylPeriod c).1,
      (cylShiftStart c i k).2 + δ * (cylPeriod c).2) by ext <;> simp [cylShiftStart_def] <;> ring,
    eastHeightSum_translate (cylShiftStart c i k) (δ * (cylPeriod c).1, δ * (cylPeriod c).2) s]

/-- Tail-swapped step list for path `i` when swapping tails of paths `a` and `b` at `(t_a, t_b)`. -/
@[expose] def swapSteps {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L)
    (a b : Fin r) (t_a t_b : ℕ) (i : Fin r) : List Bool :=
  if i = a then (cfg.paths a).steps.take t_a ++ (cfg.paths b).steps.drop t_b
  else if i = b then (cfg.paths b).steps.take t_b ++ (cfg.paths a).steps.drop t_a
  else (cfg.paths i).steps

theorem swapSteps_def {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L)
    (a b : Fin r) (t_a t_b : ℕ) (i : Fin r) :
    swapSteps cfg a b t_a t_b i =
      if i = a then (cfg.paths a).steps.take t_a ++ (cfg.paths b).steps.drop t_b
      else if i = b then (cfg.paths b).steps.take t_b ++ (cfg.paths a).steps.drop t_a
      else (cfg.paths i).steps := rfl

/-- Tail-swapped winding vector for paths `a` and `b` with shift `m`. -/
@[expose] def swapWinding (k : Fin r → ℤ) (a b : Fin r) (m : ℤ) (i : Fin r) : ℤ :=
  if i = a then k a - m else if i = b then k b + m else k i

theorem swapWinding_def (k : Fin r → ℤ) (a b : Fin r) (m : ℤ) (i : Fin r) :
    swapWinding k a b m i = if i = a then k a - m else if i = b then k b + m else k i := rfl

/-- `swapWinding` preserves the coordinate sum whenever `a ≠ b`. -/
theorem sum_swapWinding (k : Fin r → ℤ) {a b : Fin r} (hab : a ≠ b) (m : ℤ) :
    ∑ i : Fin r, swapWinding k a b m i = ∑ i : Fin r, k i := by
  have hd := sum_sub_sum_of_eq_off_pair (F' := swapWinding k a b m) (F := k) hab
    (fun i hia hib ↦ by simp [swapWinding_def, hia, hib])
  have ha : swapWinding k a b m a = k a - m := by simp [swapWinding_def]
  have hb : swapWinding k a b m b = k b + m := by simp [swapWinding_def, hab.symm]
  linarith

/-- Swap the tails of paths `a` and `b` at matching cylinder vertices `t_a, t_b`. -/
@[expose] def swapConfig [NeZero r] {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L)
    (a b : Fin r) (hab : a ≠ b) (t_a t_b : ℕ)
    (hkey : cylKey c ((cfg.paths a).vertex t_a) = cylKey c ((cfg.paths b).vertex t_b)) :
    CylConfig c N L := by
  let m : ℤ := (((cfg.paths b).vertex t_b).2 - ((cfg.paths a).vertex t_a).2) / (r : ℤ)
  have hm_spec := shift_spec_of_cylKey_eq hkey
  refine ⟨swapWinding cfg.k a b m, (sum_swapWinding cfg.k hab m).trans cfg.k_sum,
    cfg.perm * Equiv.swap a b, fun i ↦ ⟨swapSteps cfg a b t_a t_b i, ?_⟩⟩
  by_cases hia : i = a
  · subst hia; simp only [swapWinding_def, swapSteps_def, ↓reduceIte, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left]
    rw [endPoint_append, sub_eq_add_neg, endPoint_cylShiftStart_add, ← LatticePath.vertex_def,
      show (((cfg.paths i).vertex t_a).1 + (-m) * (cylPeriod c).1,
        ((cfg.paths i).vertex t_a).2 + (-m) * (cylPeriod c).2) = (cfg.paths b).vertex t_b by
        ext <;> [linarith [hm_spec.1]; linarith [hm_spec.2]],
      LatticePath.vertex_def, ← endPoint_append, List.take_append_drop, (cfg.paths b).endPoint_eq]
  · by_cases hib : i = b
    · subst hib; simp only [swapWinding_def, swapSteps_def, hab.symm, ↓reduceIte,
        Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      rw [endPoint_append, endPoint_cylShiftStart_add, ← LatticePath.vertex_def,
        show (((cfg.paths i).vertex t_b).1 + m * (cylPeriod c).1,
          ((cfg.paths i).vertex t_b).2 + m * (cylPeriod c).2) = (cfg.paths a).vertex t_a by
          ext <;> [linarith [hm_spec.1]; linarith [hm_spec.2]],
        LatticePath.vertex_def, ← endPoint_append, List.take_append_drop, (cfg.paths a).endPoint_eq]
    · simp only [swapWinding_def, swapSteps_def, hia, hib, ↓reduceIte, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hia hib, (cfg.paths i).endPoint_eq]

@[simp] private theorem swapConfig_k [NeZero r] {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L)
    (a b : Fin r) (hab : a ≠ b) (t_a t_b : ℕ)
    (hkey : cylKey c ((cfg.paths a).vertex t_a) = cylKey c ((cfg.paths b).vertex t_b)) :
    (swapConfig cfg a b hab t_a t_b hkey).k = swapWinding cfg.k a b
      ((((cfg.paths b).vertex t_b).2 - ((cfg.paths a).vertex t_a).2) / (r : ℤ)) := rfl

@[simp] private theorem swapConfig_perm [NeZero r] {c : Fin r → ℕ} {N L : ℕ}
    (cfg : CylConfig c N L) (a b : Fin r) (hab : a ≠ b) (t_a t_b : ℕ)
    (hkey : cylKey c ((cfg.paths a).vertex t_a) = cylKey c ((cfg.paths b).vertex t_b)) :
    (swapConfig cfg a b hab t_a t_b hkey).perm = cfg.perm * Equiv.swap a b := rfl

@[simp] private theorem swapConfig_steps [NeZero r] {c : Fin r → ℕ} {N L : ℕ}
    (cfg : CylConfig c N L) (a b : Fin r) (hab : a ≠ b) (t_a t_b : ℕ)
    (hkey : cylKey c ((cfg.paths a).vertex t_a) = cylKey c ((cfg.paths b).vertex t_b)) (i : Fin r) :
    ((swapConfig cfg a b hab t_a t_b hkey).paths i).steps = swapSteps cfg a b t_a t_b i := rfl

private theorem swapConfig_sign [NeZero r] {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L)
    (a b : Fin r) (hab : a ≠ b) (t_a t_b : ℕ)
    (hkey : cylKey c ((cfg.paths a).vertex t_a) = cylKey c ((cfg.paths b).vertex t_b)) :
    Equiv.Perm.sign (swapConfig cfg a b hab t_a t_b hkey).perm = -Equiv.Perm.sign cfg.perm := by
  rw [swapConfig_perm, map_mul, Equiv.Perm.sign_swap hab, mul_neg, mul_one]

private theorem windingPhi_swapWinding_sub {c : Fin r → ℕ} (k : Fin r → ℤ)
    {a b : Fin r} (hab : a ≠ b) (m : ℤ) :
    windingPhi c (swapWinding k a b m) - windingPhi c k =
      m * (cylPeriod c).2 *
        (((cylShiftStart c a (k a)).1 - (cylShiftStart c b (k b)).1) - m * (cylPeriod c).1) := by
  let G (u : Fin r → ℤ) (i : Fin r) : ℤ :=
    (r : ℤ) * ((profileSum c + r : ℕ) : ℤ) * (u i * (u i - 1) / 2) + (r : ℤ) * (i.val : ℤ) * u i
  have hd := sum_sub_sum_of_eq_off_pair (F' := G (swapWinding k a b m)) (F := G k) hab
    (fun i hia hib ↦ by simp [G, swapWinding_def, hia, hib])
  have hmul := congrArg ((r : ℤ) * ((profileSum c + r : ℕ) : ℤ) * ·)
    (show ((k a - m) * (k a - m - 1) / 2) + ((k b + m) * (k b + m - 1) / 2) -
        (k a * (k a - 1) / 2 + k b * (k b - 1) / 2) = m * (k b - k a) + m ^ 2 by
      have := two_mul_choose2 (k a); have := two_mul_choose2 (k b)
      have := two_mul_choose2 (k a - m); have := two_mul_choose2 (k b + m); linarith)
  simp only [windingPhi_def]; change (∑ i, G (swapWinding k a b m) i) - (∑ i, G k i) = _
  rw [hd, show m * (cylPeriod c).2 * (((cylShiftStart c a (k a)).1 -
      (cylShiftStart c b (k b)).1) - m * (cylPeriod c).1) =
    (r : ℤ) * ((profileSum c + r : ℕ) : ℤ) * (m * (k b - k a) + m ^ 2) +
      (r : ℤ) * (b.val : ℤ) * m - (r : ℤ) * (a.val : ℤ) * m by
    simp only [cylShiftStart_def, cylPeriod_def]; ring]
  have ha : swapWinding k a b m a = k a - m := by simp [swapWinding_def]
  have hb : swapWinding k a b m b = k b + m := by simp [swapWinding_def, hab.symm]
  simp only [G, ha, hb]; linarith

private theorem swapConfig_weight [NeZero r] {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L)
    (a b : Fin r) (hab : a ≠ b) (t_a t_b : ℕ)
    (hkey : cylKey c ((cfg.paths a).vertex t_a) = cylKey c ((cfg.paths b).vertex t_b)) :
    cylConfigWeight (swapConfig cfg a b hab t_a t_b hkey) = cylConfigWeight cfg := by
  let cfg' := swapConfig cfg a b hab t_a t_b hkey
  let m : ℤ := (((cfg.paths b).vertex t_b).2 - ((cfg.paths a).vertex t_a).2) / (r : ℤ)
  have hm_spec := shift_spec_of_cylKey_eq hkey
  have heast_a : eastHeightSum (cylShiftStart c a (cfg'.k a)) (cfg'.paths a).steps =
      eastHeightSum (cylShiftStart c a (cfg.k a)) ((cfg.paths a).steps.take t_a) +
      eastHeightSum ((cfg.paths b).vertex t_b) ((cfg.paths b).steps.drop t_b) -
      m * (cylPeriod c).2 * (((cfg.paths a).steps.take t_a).count false : ℤ) := by
    simp only [cfg', swapConfig_steps, swapSteps_def, swapConfig_k, swapWinding_def, ↓reduceIte]
    rw [eastHeightSum_append, sub_eq_add_neg, eastHeightSum_cylShiftStart_add,
      endPoint_cylShiftStart_add, ← LatticePath.vertex_def,
      show (((cfg.paths a).vertex t_a).1 + (-m) * (cylPeriod c).1,
        ((cfg.paths a).vertex t_a).2 + (-m) * (cylPeriod c).2) = (cfg.paths b).vertex t_b by
        ext <;> [linarith [hm_spec.1]; linarith [hm_spec.2]]]; ring
  have heast_b : eastHeightSum (cylShiftStart c b (cfg'.k b)) (cfg'.paths b).steps =
      eastHeightSum (cylShiftStart c b (cfg.k b)) ((cfg.paths b).steps.take t_b) +
      eastHeightSum ((cfg.paths a).vertex t_a) ((cfg.paths a).steps.drop t_a) +
      m * (cylPeriod c).2 * (((cfg.paths b).steps.take t_b).count false : ℤ) := by
    simp only [cfg', swapConfig_steps, swapSteps_def, swapConfig_k, swapWinding_def, hab.symm,
      ↓reduceIte]
    rw [eastHeightSum_append, eastHeightSum_cylShiftStart_add, endPoint_cylShiftStart_add,
      ← LatticePath.vertex_def, show (((cfg.paths b).vertex t_b).1 + m * (cylPeriod c).1,
        ((cfg.paths b).vertex t_b).2 + m * (cylPeriod c).2) = (cfg.paths a).vertex t_a by
        ext <;> [linarith [hm_spec.1]; linarith [hm_spec.2]]]; ring
  have horig (i : Fin r) (t : ℕ) : eastHeightSum (cylShiftStart c i (cfg.k i)) (cfg.paths i).steps =
      eastHeightSum (cylShiftStart c i (cfg.k i)) ((cfg.paths i).steps.take t) +
      eastHeightSum ((cfg.paths i).vertex t) ((cfg.paths i).steps.drop t) := by
    conv_lhs => rw [← List.take_append_drop t (cfg.paths i).steps]
    rw [eastHeightSum_append, ← LatticePath.vertex_def]
  have hcnt_diff : (((cfg.paths b).steps.take t_b).count false : ℤ) -
      (((cfg.paths a).steps.take t_a).count false : ℤ) =
      ((cylShiftStart c a (cfg.k a)).1 - (cylShiftStart c b (cfg.k b)).1) -
        m * (cylPeriod c).1 := by
    have hv1 : ((cfg.paths a).vertex t_a).1 =
      (cylShiftStart c a (cfg.k a)).1 + (((cfg.paths a).steps.take t_a).count false : ℤ) := rfl
    have hv2 : ((cfg.paths b).vertex t_b).1 =
      (cylShiftStart c b (cfg.k b)).1 + (((cfg.paths b).steps.take t_b).count false : ℤ) := rfl
    linarith [hm_spec.1]
  let F' (i : Fin r) := eastHeightSum (cylShiftStart c i (cfg'.k i)) (cfg'.paths i).steps
  let F (i : Fin r) := eastHeightSum (cylShiftStart c i (cfg.k i)) (cfg.paths i).steps
  have hd_east := sum_sub_sum_of_eq_off_pair (F' := F') (F := F) hab fun i hia hib ↦ by
    simp [F', F, cfg', swapConfig_steps, swapSteps_def, swapConfig_k, swapWinding_def, hia, hib]
  have hsum_east : (∑ i : Fin r, F' i) - (∑ i : Fin r, F i) =
      windingPhi c (swapWinding cfg.k a b m) - windingPhi c cfg.k := by
    rw [windingPhi_swapWinding_sub (c := c) cfg.k hab m, hd_east]; dsimp only [F', F]
    rw [heast_a, heast_b, horig a t_a, horig b t_b, ← hcnt_diff]; ring
  simp only [cylConfigWeight_def]
  change (∑ i, F' i) - windingPhi c (swapWinding cfg.k a b m) + _ = _; linarith

private theorem swapConfig_vertex_a_le [NeZero r] {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L)
    (a b : Fin r) (hab : a ≠ b) (t_a t_b : ℕ) (ht_a : t_a ≤ (cfg.paths a).steps.length)
    (hkey : cylKey c ((cfg.paths a).vertex t_a) = cylKey c ((cfg.paths b).vertex t_b))
    {t : ℕ} (ht : t ≤ t_a) :
    let m : ℤ := (((cfg.paths b).vertex t_b).2 - ((cfg.paths a).vertex t_a).2) / (r : ℤ)
    ((swapConfig cfg a b hab t_a t_b hkey).paths a).vertex t =
      (((cfg.paths a).vertex t).1 + (-m) * (cylPeriod c).1,
       ((cfg.paths a).vertex t).2 + (-m) * (cylPeriod c).2) := by
  dsimp only; rw [LatticePath.vertex_def, swapConfig_steps, swapSteps_def, ite_eq_left rfl,
    List.take_append_of_le_length (by rw [List.length_take_of_le ht_a]; omega), List.take_take,
    Nat.min_eq_left ht, swapConfig_k]
  simp only [swapWinding_def, ↓reduceIte]; rw [sub_eq_add_neg, endPoint_cylShiftStart_add]; rfl

private theorem swapConfig_vertex_b_le [NeZero r] {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L)
    (a b : Fin r) (hab : a ≠ b) (t_a t_b : ℕ) (ht_b : t_b ≤ (cfg.paths b).steps.length)
    (hkey : cylKey c ((cfg.paths a).vertex t_a) = cylKey c ((cfg.paths b).vertex t_b))
    {t : ℕ} (ht : t ≤ t_b) :
    let m : ℤ := (((cfg.paths b).vertex t_b).2 - ((cfg.paths a).vertex t_a).2) / (r : ℤ)
    ((swapConfig cfg a b hab t_a t_b hkey).paths b).vertex t =
      (((cfg.paths b).vertex t).1 + m * (cylPeriod c).1,
       ((cfg.paths b).vertex t).2 + m * (cylPeriod c).2) := by
  dsimp only; rw [LatticePath.vertex_def, swapConfig_steps, swapSteps_def, ite_eq_right hab.symm,
    ite_eq_left rfl, List.take_append_of_le_length (by rw [List.length_take_of_le ht_b]; omega),
    List.take_take, Nat.min_eq_left ht, swapConfig_k]
  simp only [swapWinding_def, hab.symm, ↓reduceIte]; rw [endPoint_cylShiftStart_add]; rfl

private theorem swapConfig_mem_pathKeys_iff_of_pot_le [NeZero r] {c : Fin r → ℕ} {N L : ℕ}
    (cfg : CylConfig c N L) (a b : Fin r) (hab : a ≠ b) (t_a t_b : ℕ)
    (ht_a : t_a ≤ (cfg.paths a).steps.length) (ht_b : t_b ≤ (cfg.paths b).steps.length)
    (hkey : cylKey c ((cfg.paths a).vertex t_a) = cylKey c ((cfg.paths b).vertex t_b))
    (i : Fin r) {key : ℤ × ℤ} (hpot : key.1 ≤ cylPotential c ((cfg.paths a).vertex t_a)) :
    key ∈ pathKeys (swapConfig cfg a b hab t_a t_b hkey) i ↔ key ∈ pathKeys cfg i := by
  let cfg' := swapConfig cfg a b hab t_a t_b hkey
  have hpot_ab : cylPotential c ((cfg.paths a).vertex t_a) =
      cylPotential c ((cfg.paths b).vertex t_b) := congrArg Prod.fst hkey
  have hva (t : ℕ) (ht : t ≤ t_a) : cylKey c ((cfg'.paths a).vertex t) =
      cylKey c ((cfg.paths a).vertex t) := by
    rw [swapConfig_vertex_a_le cfg a b hab t_a t_b ht_a hkey ht, cylKey_add_mul_period]
  have hvb (t : ℕ) (ht : t ≤ t_b) : cylKey c ((cfg'.paths b).vertex t) =
      cylKey c ((cfg.paths b).vertex t) := by
    rw [swapConfig_vertex_b_le cfg a b hab t_a t_b ht_b hkey ht, cylKey_add_mul_period]
  have hdir {A₁ E₁ A₂ E₂ : ℤ × ℤ} (P₁ : LatticePath A₁ E₁) (P₂ : LatticePath A₂ E₂)
      (t₀ : ℕ) (ht₂ : t₀ ≤ P₂.steps.length) (hp₀ : key.1 ≤ cylPotential c (P₁.vertex t₀))
      (hv : ∀ t ≤ t₀, cylKey c (P₁.vertex t) = cylKey c (P₂.vertex t)) :
      (∃ t ≤ P₁.steps.length, cylKey c (P₁.vertex t) = key) →
        ∃ t ≤ P₂.steps.length, cylKey c (P₂.vertex t) = key := fun ⟨t, ht, htk⟩ ↦ by
    have hle : t ≤ t₀ := by
      by_contra hgt; have := cylPotential_strictMono (c := c) P₁ (not_le.mp hgt) ht
      have hp_t : cylPotential c (P₁.vertex t) = key.1 := congrArg Prod.fst htk; omega
    exact ⟨t, le_trans hle ht₂, (hv t hle).symm.trans htk⟩
  by_cases hia : i = a
  · subst hia; simp only [mem_pathKeys]
    have hp_eq : cylPotential c ((cfg'.paths i).vertex t_a) =
        cylPotential c ((cfg.paths i).vertex t_a) := congrArg Prod.fst (hva t_a le_rfl)
    refine ⟨hdir (cfg'.paths i) (cfg.paths i) t_a ht_a (by omega) hva,
      hdir (cfg.paths i) (cfg'.paths i) t_a ?_ hpot fun t ht ↦ (hva t ht).symm⟩
    rw [swapConfig_steps, swapSteps_def, ite_eq_left rfl, List.length_append,
      List.length_take_of_le ht_a]; omega
  · by_cases hib : i = b
    · subst hib; simp only [mem_pathKeys]
      have hp_eq : cylPotential c ((cfg'.paths i).vertex t_b) =
          cylPotential c ((cfg.paths i).vertex t_b) := congrArg Prod.fst (hvb t_b le_rfl)
      refine ⟨hdir (cfg'.paths i) (cfg.paths i) t_b ht_b (by omega) hvb,
        hdir (cfg.paths i) (cfg'.paths i) t_b ?_ (by omega) fun t ht ↦ (hvb t ht).symm⟩
      rw [swapConfig_steps, swapSteps_def, ite_eq_right hab.symm, ite_eq_left rfl,
        List.length_append, List.length_take_of_le ht_b]; omega
    · simp only [mem_pathKeys, LatticePath.vertex_def]
      change (∃ t ≤ (cfg'.paths i).steps.length,
        cylKey c (endPoint (cylShiftStart c i (cfg'.k i)) ((cfg'.paths i).steps.take t)) = key) ↔ _
      rw [show (cfg'.paths i).steps = (cfg.paths i).steps by simp [cfg', swapSteps_def, hia, hib],
        show cfg'.k i = cfg.k i by simp [cfg', swapWinding_def, hia, hib]]

private theorem take_append_drop_swap {α : Type*} {s₁ s₂ : List α} {t₁ t₂ : ℕ}
    (ht₁ : t₁ ≤ s₁.length) (ht₂ : t₂ ≤ s₂.length) :
    (s₁.take t₁ ++ s₂.drop t₂).take t₁ ++ (s₂.take t₂ ++ s₁.drop t₁).drop t₂ = s₁ := by
  rw [List.take_append_of_le_length (by rw [List.length_take_of_le ht₁]), List.take_take,
    Nat.min_self, List.drop_append_of_le_length (by rw [List.length_take_of_le ht₂]),
    List.drop_eq_nil_of_le (by rw [List.length_take_of_le ht₂]), List.nil_append,
    List.take_append_drop]

private theorem swapConfig_involutive [NeZero r] {c : Fin r → ℕ} {N L : ℕ}
    (cfg : CylConfig c N L) (a b : Fin r) (hab : a ≠ b) (t_a t_b : ℕ)
    (ht_a : t_a ≤ (cfg.paths a).steps.length) (ht_b : t_b ≤ (cfg.paths b).steps.length)
    (hkey : cylKey c ((cfg.paths a).vertex t_a) = cylKey c ((cfg.paths b).vertex t_b))
    (hkey' : cylKey c (((swapConfig cfg a b hab t_a t_b hkey).paths a).vertex t_a) =
      cylKey c (((swapConfig cfg a b hab t_a t_b hkey).paths b).vertex t_b)) :
    swapConfig (swapConfig cfg a b hab t_a t_b hkey) a b hab t_a t_b hkey' = cfg := by
  let cfg' := swapConfig cfg a b hab t_a t_b hkey
  let m : ℤ := (((cfg.paths b).vertex t_b).2 - ((cfg.paths a).vertex t_a).2) / (r : ℤ)
  have hm_spec := shift_spec_of_cylKey_eq hkey
  have hv_a' : (cfg'.paths a).vertex t_a = (cfg.paths b).vertex t_b := by
    rw [swapConfig_vertex_a_le cfg a b hab t_a t_b ht_a hkey le_rfl]
    ext <;> [linarith [hm_spec.1]; linarith [hm_spec.2]]
  have hv_b' : (cfg'.paths b).vertex t_b = (cfg.paths a).vertex t_a := by
    rw [swapConfig_vertex_b_le cfg a b hab t_a t_b ht_b hkey le_rfl]
    ext <;> [linarith [hm_spec.1]; linarith [hm_spec.2]]
  have hm' : (((cfg'.paths b).vertex t_b).2 - ((cfg'.paths a).vertex t_a).2) / (r : ℤ) = -m := by
    rw [hv_a', hv_b', hm_spec.2, show ((cfg.paths b).vertex t_b).2 + m * (cylPeriod c).2 -
        ((cfg.paths b).vertex t_b).2 = (-m) * (r : ℤ) by simp only [cylPeriod_def]; ring,
      Int.mul_ediv_cancel _ (Nat.cast_ne_zero.mpr (NeZero.ne r))]
  refine CylConfig.ext_steps (funext fun i ↦ ?_)
    (by rw [swapConfig_perm, swapConfig_perm, mul_assoc, Equiv.swap_mul_self, mul_one]) fun i ↦ ?_
  · rw [swapConfig_k, hm']; by_cases hia : i = a
    · subst hia; simp [swapWinding_def, m]
    · by_cases hib : i = b <;> [simp [hib, swapWinding_def, m, hab.symm];
        simp [swapWinding_def, hia, hib]]
  · rw [swapConfig_steps]; by_cases hia : i = a
    · subst hia; simp only [swapSteps_def, ↓reduceIte, swapConfig_steps, hab.symm]
      exact take_append_drop_swap ht_a ht_b
    · by_cases hib : i = b
      · subst hib; simp only [swapSteps_def, hab.symm, ↓reduceIte, swapConfig_steps]
        exact take_append_drop_swap ht_b ht_a
      · simp only [swapSteps_def, hia, hib, ↓reduceIte, swapConfig_steps]

/-- Linear lexicographic embedding `ℤ × ℤ → ℤ ×ₗ ℤ` used to choose the canonical first
colliding cylinder vertex class `(pot, y mod r)`. -/
@[expose] def lexKey (p : ℤ × ℤ) : ℤ ×ₗ ℤ := toLex p

theorem lexKey_def (p : ℤ × ℤ) : lexKey p = toLex p := rfl

@[simp, grind =] theorem ofLex_lexKey (p : ℤ × ℤ) : ofLex (lexKey p) = p := rfl

/-- Canonical sign-reversing involution on `CylConfig c N L`: fixes non-intersecting configurations
and swaps tails at the lexicographically smallest colliding cylinder vertex class `(pot, y mod r)`
for the two smallest indices `a < b` visiting it. -/
@[expose] noncomputable def cylInvolution [NeZero r] {c : Fin r → ℕ} {N L : ℕ}
    (cfg : CylConfig c N L) : CylConfig c N L := by
  classical
  by_cases hne : (collisionKeys cfg).Nonempty
  · let key₀ : ℤ × ℤ := ofLex ((collisionKeys cfg).image lexKey |>.min' (hne.image lexKey))
    have hkey₀_mem : key₀ ∈ collisionKeys cfg := by
      rcases Finset.mem_image.mp (Finset.min'_mem _ (hne.image lexKey)) with ⟨k, hk, hkeq⟩
      rwa [show key₀ = k by simp [key₀, ← hkeq]]
    let S : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ key₀ ∈ pathKeys cfg i
    have hS_card : 2 ≤ S.card := (Finset.mem_filter.mp hkey₀_mem).2
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin r := S.min' hS_ne; have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
    have hSa_ne : (S.erase a).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha_mem]; omega)
    let b : Fin r := (S.erase a).min' hSa_ne
    have hb_er : b ∈ S.erase a := Finset.min'_mem (S.erase a) hSa_ne
    have hex_a := (mem_pathKeys cfg a key₀).mp (Finset.mem_filter.mp ha_mem).2
    have hex_b :=
      (mem_pathKeys cfg b key₀).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hb_er).2).2
    exact swapConfig cfg a b (Finset.mem_erase.mp hb_er).1.symm (Classical.choose hex_a)
      (Classical.choose hex_b)
      ((Classical.choose_spec hex_a).2.trans (Classical.choose_spec hex_b).2.symm)
  · exact cfg

/-- `cylInvolution` fixes every cylindrically non-intersecting configuration. -/
theorem cylInvolution_of_nonIntersecting [NeZero r] {c : Fin r → ℕ} {N L : ℕ}
    {cfg : CylConfig c N L} (h : IsCylNonIntersecting cfg) : cylInvolution cfg = cfg := by
  classical
  simp only [cylInvolution, isCylNonIntersecting_def] at *; rw [dite_eq_right (by simp [h])]

/-- `cylInvolution` preserves `cylConfigWeight` on every configuration. -/
theorem cylInvolution_weight [NeZero r] {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) :
    cylConfigWeight (cylInvolution cfg) = cylConfigWeight cfg := by
  classical
  unfold cylInvolution; split_ifs with hne <;> [exact swapConfig_weight cfg _ _ _ _ _ _; rfl]

/-- `cylInvolution` reverses the sign of `cfg.perm` on every intersecting configuration. -/
theorem cylInvolution_sign_of_not_nonIntersecting [NeZero r] {c : Fin r → ℕ} {N L : ℕ}
    {cfg : CylConfig c N L} (h : ¬ IsCylNonIntersecting cfg) :
    Equiv.Perm.sign (cylInvolution cfg).perm = -Equiv.Perm.sign cfg.perm := by
  classical unfold cylInvolution; rw [dite_eq_left (Finset.ne_empty_iff_nonempty.mp h)]
  exact swapConfig_sign cfg _ _ _ _ _ _

/-- `cylInvolution` is an involution (`cylInvolution (cylInvolution cfg) = cfg`). -/
theorem cylInvolution_involutive [NeZero r] {c : Fin r → ℕ} {N L : ℕ} (cfg : CylConfig c N L) :
    cylInvolution (cylInvolution cfg) = cfg := by
  classical
  by_cases hne : (collisionKeys cfg).Nonempty
  · let key₀ : ℤ × ℤ := ofLex ((collisionKeys cfg).image lexKey |>.min' (hne.image lexKey))
    have hkey₀_mem : key₀ ∈ collisionKeys cfg := by
      rcases Finset.mem_image.mp (Finset.min'_mem _ (hne.image lexKey)) with ⟨k, hk, hkeq⟩
      rwa [show key₀ = k by simp [key₀, ← hkeq]]
    have hkey₀_min (k : ℤ × ℤ) (hk : k ∈ collisionKeys cfg) : lexKey key₀ ≤ lexKey k := by
      simpa [key₀, lexKey_def] using
        Finset.min'_le ((collisionKeys cfg).image lexKey) (lexKey k) (Finset.mem_image_of_mem _ hk)
    let S : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ key₀ ∈ pathKeys cfg i
    have hS_card : 2 ≤ S.card := (Finset.mem_filter.mp hkey₀_mem).2
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin r := S.min' hS_ne; have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
    have hSa_ne : (S.erase a).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha_mem]; omega)
    let b : Fin r := (S.erase a).min' hSa_ne
    have hb_er : b ∈ S.erase a := Finset.min'_mem (S.erase a) hSa_ne
    have hab : a ≠ b := (Finset.mem_erase.mp hb_er).1.symm
    have hex_a := (mem_pathKeys cfg a key₀).mp (Finset.mem_filter.mp ha_mem).2
    have hex_b :=
      (mem_pathKeys cfg b key₀).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hb_er).2).2
    let t_a : ℕ := Classical.choose hex_a; let t_b : ℕ := Classical.choose hex_b
    have hta := Classical.choose_spec hex_a; have htb := Classical.choose_spec hex_b
    let cfg' := swapConfig cfg a b hab t_a t_b (hta.2.trans htb.2.symm)
    rw [show cylInvolution cfg = cfg' by unfold cylInvolution; rw [dite_eq_left hne]]
    have hpot_eq : cylPotential c ((cfg.paths a).vertex t_a) = key₀.1 := congrArg Prod.fst hta.2
    have hsame (k : ℤ × ℤ) (hk : k.1 ≤ key₀.1) (i : Fin r) :
        k ∈ pathKeys cfg' i ↔ k ∈ pathKeys cfg i :=
      swapConfig_mem_pathKeys_iff_of_pot_le cfg a b hab t_a t_b hta.1 htb.1
        (hta.2.trans htb.2.symm) i (by omega)
    have hsame_col (k : ℤ × ℤ) (hk : k.1 ≤ key₀.1) :
        k ∈ collisionKeys cfg' ↔ k ∈ collisionKeys cfg := by
      simp only [collisionKeys_def, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and]; simp_rw [hsame k hk]
    have hkey₀_mem' : key₀ ∈ collisionKeys cfg' := (hsame_col key₀ le_rfl).mpr hkey₀_mem
    have hne' : (collisionKeys cfg').Nonempty := ⟨key₀, hkey₀_mem'⟩
    have hmin' : ((collisionKeys cfg').image lexKey).min' (hne'.image lexKey) = lexKey key₀ := by
      refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hkey₀_mem'))
        (Finset.le_min' _ _ _ fun x hx ↦ ?_)
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact if hle : k.1 ≤ key₀.1 then hkey₀_min k ((hsame_col k hle).mp hk)
        else le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by omega)))
    have hS' : (Finset.univ.filter fun i : Fin r ↦ key₀ ∈ pathKeys cfg' i) = S := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hsame key₀ le_rfl]
    have hlen_a' : t_a ≤ (cfg'.paths a).steps.length := by
      rw [swapConfig_steps, swapSteps_def, ite_eq_left rfl, List.length_append,
        List.length_take_of_le hta.1]; omega
    have hlen_b' : t_b ≤ (cfg'.paths b).steps.length := by
      rw [swapConfig_steps, swapSteps_def, ite_eq_right hab.symm, ite_eq_left rfl,
        List.length_append, List.length_take_of_le htb.1]; omega
    have hka' : cylKey c ((cfg'.paths a).vertex t_a) = key₀ := by
      rw [swapConfig_vertex_a_le cfg a b hab t_a t_b hta.1 _ le_rfl, cylKey_add_mul_period, hta.2]
    have hkb' : cylKey c ((cfg'.paths b).vertex t_b) = key₀ := by
      rw [swapConfig_vertex_b_le cfg a b hab t_a t_b htb.1 _ le_rfl, cylKey_add_mul_period, htb.2]
    have hinv_eq : cylInvolution cfg' = swapConfig cfg' a b hab t_a t_b (hka'.trans hkb'.symm) := by
      unfold cylInvolution; rw [dite_eq_left hne']; dsimp only
      set k₁ : ℤ × ℤ := ofLex (((collisionKeys cfg').image lexKey).min' (hne'.image lexKey))
      have hk₁ : k₁ = key₀ := by simp [k₁, hmin']
      set S₁ : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ k₁ ∈ pathKeys cfg' i
      have hS₁ : S₁ = S := by simp only [S₁, hk₁, hS']
      have hsub : ∀ (k₁ : ℤ × ℤ) (_ : k₁ = key₀) (S₁ : Finset (Fin r)) (_ : S₁ = S)
          (hS₁_ne : S₁.Nonempty) (hS₁_er : (S₁.erase (S₁.min' hS₁_ne)).Nonempty)
          (hab₁ : S₁.min' hS₁_ne ≠ (S₁.erase (S₁.min' hS₁_ne)).min' hS₁_er) (ta₁ tb₁ : ℕ)
          (_ : ta₁ ≤ (cfg'.paths (S₁.min' hS₁_ne)).steps.length)
          (_ : tb₁ ≤ (cfg'.paths ((S₁.erase (S₁.min' hS₁_ne)).min' hS₁_er)).steps.length)
          (hka₁ : cylKey c ((cfg'.paths (S₁.min' hS₁_ne)).vertex ta₁) = k₁)
          (hkb₁ : cylKey c ((cfg'.paths ((S₁.erase (S₁.min' hS₁_ne)).min' hS₁_er)).vertex tb₁) =
            k₁),
          swapConfig cfg' (S₁.min' hS₁_ne) ((S₁.erase (S₁.min' hS₁_ne)).min' hS₁_er)
              hab₁ ta₁ tb₁ (hka₁.trans hkb₁.symm) =
            swapConfig cfg' a b hab t_a t_b (hka'.trans hkb'.symm) := by
        rintro _ rfl _ rfl _ _ _ ta₁ tb₁ hta₁ htb₁ hka₁ hkb₁
        obtain rfl := eq_of_cylKey_eq_on_path _ hta₁ hlen_a' (hka₁.trans hka'.symm)
        obtain rfl := eq_of_cylKey_eq_on_path _ htb₁ hlen_b' (hkb₁.trans hkb'.symm); rfl
      generalize_proofs _ hS₁_ne hS₁_er hab₁ ha₁_ex hb₁_ex
      exact hsub k₁ hk₁ S₁ hS₁ hS₁_ne hS₁_er hab₁ _ _ (Classical.choose_spec ha₁_ex).1
        (Classical.choose_spec hb₁_ex).1 (Classical.choose_spec ha₁_ex).2
        (Classical.choose_spec hb₁_ex).2
    rw [hinv_eq]; exact swapConfig_involutive cfg a b hab t_a t_b hta.1 htb.1 _ _
  · have hfix : cylInvolution cfg = cfg := by unfold cylInvolution; rw [dite_eq_right hne]
    rw [hfix, hfix]

end Involution

/-! ### Fixed Points and Crossing Helpers -/

section FixedPoints

variable {r : ℕ} [NeZero r]

private theorem nonIntersecting_no_cross {c : Fin r → ℕ} {N L : ℕ} {cfg : CylConfig c N L}
    (hni : IsCylNonIntersecting cfg) (i₁ i₂ : Fin r) (m₁ m₂ : ℤ)
    (hlt : m₁ < m₂ ∨ (m₁ = m₂ ∧ i₁.val < i₂.val)) :
    ¬ ((m₂ - cfg.k i₂ < m₁ - cfg.k i₁) ∨
      (m₂ - cfg.k i₂ = m₁ - cfg.k i₁ ∧ (cfg.perm i₂).val < (cfg.perm i₁).val)) := fun hgt ↦ by
  have hdisj := (isCylNonIntersecting_iff_disjoint_translate cfg).mp hni
  let P₁ := (cfg.paths i₁).translate ((m₁ - cfg.k i₁) * (cylPeriod c).1,
    (m₁ - cfg.k i₁) * (cylPeriod c).2)
  let P₂ := (cfg.paths i₂).translate ((m₂ - cfg.k i₂) * (cylPeriod c).1,
    (m₂ - cfg.k i₂) * (cylPeriod c).2)
  have hA := cylShiftStart_strict_SE c hlt; have hE := cylShiftEnd_strict_SE c N L hgt
  have hsx (i : Fin r) (m : ℤ) : (cylShiftStart c i (cfg.k i)).1 +
      (m - cfg.k i) * (cylPeriod c).1 = (cylShiftStart c i m).1 := by simp [cylShiftStart_def]; ring
  have hsy (i : Fin r) (m : ℤ) : (cylShiftStart c i (cfg.k i)).2 +
      (m - cfg.k i) * (cylPeriod c).2 = (cylShiftStart c i m).2 := by simp [cylShiftStart_def]; ring
  obtain ⟨p, hp1, hp2⟩ := LatticePath.exists_shared_vertex_of_cross P₁ P₂
    (by simpa only [hsx] using hA.1) (by simpa only [hsy] using hA.2) hE.1 hE.2
  rw [LatticePath.mem_vertices_translate] at hp1 hp2
  have hne_pair : i₁ ≠ i₂ ∨ (m₂ - cfg.k i₂) - (m₁ - cfg.k i₁) ≠ 0 :=
    if hij : i₁ = i₂ then Or.inr (by subst hij; rcases hlt with h | ⟨_, h⟩ <;> omega)
    else Or.inl hij
  refine hdisj i₁ i₂ ((m₂ - cfg.k i₂) - (m₁ - cfg.k i₁)) hne_pair _ hp1 ?_
  rw [LatticePath.mem_vertices_translate]; convert hp2 using 1; ext <;> ring

private theorem strictMono_surjective_zero_sum_eq_id {g : ℤ → ℤ} (hg_mono : StrictMono g)
    (hg_surj : Function.Surjective g)
    (hg_sum : ∑ i : Fin r, g (i.val : ℤ) = ∑ i : Fin r, (i.val : ℤ)) : ∀ z : ℤ, g z = z := by
  have hg_succ (z : ℤ) : g (z + 1) = g z + 1 := by
    have hlt : g z < g (z + 1) := hg_mono (by omega)
    by_contra hne; obtain ⟨w, hw⟩ := hg_surj (g z + 1)
    have := hg_mono.lt_iff_lt.mp (show g z < g w by omega)
    have := hg_mono.lt_iff_lt.mp (show g w < g (z + 1) by omega); omega
  have hg_trans (z : ℤ) : g z = z + g 0 := by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih => rw [hg_succ, ih]; ring
    | pred n ih => have h := hg_succ (-(n : ℤ) - 1); rw [sub_add_cancel] at h; linarith
  have hsum_g : ∑ i : Fin r, g (i.val : ℤ) = ∑ i : Fin r, ((i.val : ℤ) + g 0) :=
    Finset.sum_congr rfl fun i _ ↦ hg_trans (i.val : ℤ)
  rw [hg_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_g
  have hg0 : g 0 = 0 := (mul_eq_zero.mp (by linarith : (r : ℤ) * g 0 = 0)).resolve_left
    (Nat.cast_ne_zero.mpr (NeZero.ne r))
  intro z; rw [hg_trans z, hg0, add_zero]

private theorem ediv_emod_mul_add_fin (m : ℤ) (i : Fin r) :
    (m * (r : ℤ) + (i.val : ℤ)) % (r : ℤ) = (i.val : ℤ) ∧
      (m * (r : ℤ) + (i.val : ℤ)) / (r : ℤ) = m := by
  have hr : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hmod : (m * (r : ℤ) + (i.val : ℤ)) % (r : ℤ) = (i.val : ℤ) := by
    rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt)]
  have hq := Int.mul_ediv_add_emod (m * (r : ℤ) + (i.val : ℤ)) (r : ℤ); rw [hmod] at hq
  exact ⟨hmod, by linarith [(mul_eq_zero.mp (by linarith :
    (r : ℤ) * ((m * (r : ℤ) + (i.val : ℤ)) / (r : ℤ) - m) = 0)).resolve_left hr]⟩

/-- Every cylindrically non-intersecting configuration has trivial winding `k = 0` and identity
permutation `perm = 1`. -/
theorem fixedConfig_eq_zero_id {c : Fin r → ℕ} {N L : ℕ} {cfg : CylConfig c N L}
    (hni : IsCylNonIntersecting cfg) : cfg.k = (fun _ ↦ 0) ∧ cfg.perm = 1 := by
  have hr : 0 < (r : ℤ) := Nat.cast_pos.mpr (NeZero.pos r)
  let modIdx (z : ℤ) : Fin r := ⟨(z % (r : ℤ)).toNat, by
    have := Int.emod_nonneg z hr.ne'; have := Int.emod_lt_of_pos z hr; omega⟩
  have hdecomp (z : ℤ) : z = (z / (r : ℤ)) * (r : ℤ) + ((modIdx z).val : ℤ) := by
    have h1 := Int.mul_ediv_add_emod z (r : ℤ)
    have h2 := Int.toNat_of_nonneg (Int.emod_nonneg z hr.ne'); dsimp only [modIdx]; linarith
  let g (z : ℤ) : ℤ :=
    (z / (r : ℤ) - cfg.k (modIdx z)) * (r : ℤ) + ((cfg.perm (modIdx z)).val : ℤ)
  have hg_eval (m : ℤ) (i : Fin r) :
      g (m * (r : ℤ) + (i.val : ℤ)) = (m - cfg.k i) * (r : ℤ) + ((cfg.perm i).val : ℤ) := by
    obtain ⟨hmod, hdiv⟩ := ediv_emod_mul_add_fin m i
    dsimp only [g]; rw [hdiv, show modIdx (m * (r : ℤ) + (i.val : ℤ)) = i by
      ext; simp [modIdx, hmod]]
  have hg_mono : StrictMono g := fun z₁ z₂ hz ↦ by
    set m₁ := z₁ / (r : ℤ); set m₂ := z₂ / (r : ℤ); set i₁ := modIdx z₁; set i₂ := modIdx z₂
    have hz1 : z₁ = m₁ * (r : ℤ) + (i₁.val : ℤ) := hdecomp z₁
    have hz2 : z₂ = m₂ * (r : ℤ) + (i₂.val : ℤ) := hdecomp z₂
    have hlt : m₁ < m₂ ∨ (m₁ = m₂ ∧ i₁.val < i₂.val) := by
      have := i₁.isLt; have := i₂.isLt
      rcases lt_trichotomy m₁ m₂ with hm | hm | hm
      · exact Or.inl hm
      · rw [hm] at hz1; exact Or.inr ⟨hm, by omega⟩
      · exfalso; nlinarith
    have hnc := nonIntersecting_no_cross hni i₁ i₂ m₁ m₂ hlt
    rw [show g z₁ = (m₁ - cfg.k i₁) * (r : ℤ) + ((cfg.perm i₁).val : ℤ) by rw [hz1, hg_eval],
      show g z₂ = (m₂ - cfg.k i₂) * (r : ℤ) + ((cfg.perm i₂).val : ℤ) by rw [hz2, hg_eval]]
    have hne : (m₁ - cfg.k i₁) * (r : ℤ) + ((cfg.perm i₁).val : ℤ) ≠
        (m₂ - cfg.k i₂) * (r : ℤ) + ((cfg.perm i₂).val : ℤ) := fun heq ↦ by
      have h1 := ediv_emod_mul_add_fin (m₁ - cfg.k i₁) (cfg.perm i₁)
      have h2 := ediv_emod_mul_add_fin (m₂ - cfg.k i₂) (cfg.perm i₂)
      have hval : ((cfg.perm i₁).val : ℤ) = ((cfg.perm i₂).val : ℤ) := by rw [← h1.1, heq, h2.1]
      have hi_eq : i₁ = i₂ := cfg.perm.injective (Fin.ext (Nat.cast_injective hval))
      have hdiv_eq : m₁ - cfg.k i₁ = m₂ - cfg.k i₂ := by rw [← h1.2, heq, h2.2]
      rw [hi_eq] at hdiv_eq hlt; rcases hlt with h | ⟨_, h⟩ <;> omega
    push Not at hnc; rcases lt_trichotomy (m₁ - cfg.k i₁) (m₂ - cfg.k i₂) with hm | hm | hm
    · have := (cfg.perm i₁).isLt; have := (cfg.perm i₂).isLt; nlinarith
    · have := hnc.2 hm.symm; rw [hm] at hne ⊢; omega
    · exact False.elim ((not_lt_of_ge hnc.1) hm)
  have hg_surj : Function.Surjective g := fun w ↦
    let i := cfg.perm.symm (modIdx w)
    ⟨(w / (r : ℤ) + cfg.k i) * (r : ℤ) + (i.val : ℤ), by
      rw [hg_eval, add_sub_cancel_right]; simp only [i, Equiv.apply_symm_apply, (hdecomp w).symm]⟩
  have hg_sum : ∑ i : Fin r, g (i.val : ℤ) = ∑ i : Fin r, (i.val : ℤ) := by
    have hev (i : Fin r) : g (i.val : ℤ) = -cfg.k i * (r : ℤ) + ((cfg.perm i).val : ℤ) := by
      simpa using hg_eval 0 i
    simp_rw [hev, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul,
      cfg.k_sum, zero_mul, neg_zero, zero_add]
    exact Fintype.sum_equiv cfg.perm (fun i ↦ ((cfg.perm i).val : ℤ))
      (fun i ↦ (i.val : ℤ)) (fun _ ↦ rfl)
  have hg_id := strictMono_surjective_zero_sum_eq_id hg_mono hg_surj hg_sum
  have hboth (i : Fin r) : cfg.k i = 0 ∧ cfg.perm i = i := by
    have hi := hg_id (i.val : ℤ); rw [show g (i.val : ℤ) =
      -cfg.k i * (r : ℤ) + ((cfg.perm i).val : ℤ) by simpa using hg_eval 0 i] at hi
    have := i.isLt; have := (cfg.perm i).isLt
    have hk0 : cfg.k i = 0 := by rcases lt_trichotomy (cfg.k i) 0 with h | h | h <;> nlinarith
    rw [hk0, neg_zero, zero_mul, zero_add] at hi; exact ⟨hk0, Fin.ext (Nat.cast_injective hi)⟩
  exact ⟨funext fun i ↦ (hboth i).1, Equiv.ext fun i ↦ (hboth i).2⟩

end FixedPoints

/-! ### Non-Vacuity Witnesses on Rank $2$ -/

section Examples

/-- Concrete positive witness on rank `r = 2` and profile `(1, 1)` at `N = 0`, `L = 2`:
pure East-step paths with `k = 0` and `perm = 1` form a cylindrically non-intersecting
configuration. -/
theorem exists_isCylNonIntersecting_rank2 :
    ∃ cfg : CylConfig (![1, 1] : Fin 2 → ℕ) 0 2, IsCylNonIntersecting cfg := by
  let c : Fin 2 → ℕ := ![1, 1]
  have h0 : profileTail c 0 = 1 := by decide
  have h1 : profileTail c 1 = 0 := by decide
  let P : ∀ i : Fin 2, LatticePath (cylShiftStart c i 0) (cylEnd c 0 2 i) := fun i ↦
    Fin.cases ⟨[false], by simp [cylShiftStart_def, cylEnd_def, endPoint_def, h0]⟩
      (fun j ↦ ⟨[false, false],
        by fin_cases j; simp [cylShiftStart_def, cylEnd_def, endPoint_def, h1]⟩) i
  refine ⟨⟨fun _ ↦ 0, by simp, 1, P⟩,
    (isCylNonIntersecting_iff _).mpr fun i j hij p hp q hq heq ↦ ?_⟩
  have hy (u : Fin 2) (x : ℤ × ℤ) (hx : x ∈ (P u).vertices) : x.2 = -(u.val : ℤ) := by
    rw [LatticePath.mem_vertices] at hx; rcases hx with ⟨t, _, rfl⟩
    have h1 := (P u).vertex_le_snd t; have h2 := (P u).vertex_snd_le_end t
    simp only [cylShiftStart_def, cylEnd_def, zero_mul, add_zero, zero_sub, Nat.cast_zero] at h1 h2
    exact le_antisymm h2 h1
  have hmod := congrArg Prod.snd heq; simp only [cylKey_def, hy i p hp, hy j q hq] at hmod
  fin_cases i <;> fin_cases j <;> first | exact hij rfl | norm_num at hmod

/-- Concrete negative witness on rank `r = 2` and profile `(1, 1)` at `N = 1`, `L = 2`:
swapping endpoints via `Equiv.swap 0 1` with `k = 0` yields an intersecting configuration. -/
theorem exists_not_isCylNonIntersecting_rank2 :
    ∃ cfg : CylConfig (![1, 1] : Fin 2 → ℕ) 1 2, ¬ IsCylNonIntersecting cfg := by
  let c : Fin 2 → ℕ := ![1, 1]
  have h0 : profileTail c 0 = 1 := by decide
  have h1 : profileTail c 1 = 0 := by decide
  let P : ∀ i : Fin 2,
      LatticePath (cylShiftStart c i 0) (cylEnd c 1 2 (Equiv.swap (0 : Fin 2) 1 i)) := fun i ↦
    Fin.cases ⟨[false, false, false], by simp [cylShiftStart_def, cylEnd_def, endPoint_def, h1]⟩
      (fun j ↦ ⟨[true, true],
        by fin_cases j; simp [cylShiftStart_def, cylEnd_def, endPoint_def, h0]⟩) i
  refine ⟨⟨fun _ ↦ 0, by simp, Equiv.swap 0 1, P⟩, fun hni ↦ absurd
    (congrArg (· 0) (fixedConfig_eq_zero_id hni).2 :
      Equiv.swap (0 : Fin 2) 1 0 = (1 : Equiv.Perm (Fin 2)) 0) (by decide)⟩

end Examples

end PaperLib.CylindricPartition
