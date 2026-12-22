module

public import Mathlib.Algebra.Order.Field.Basic
public import PaperLib.Algebra.ClusterScattering.ScatteringLift
public import PaperLib.Algebra.ClusterScattering.TruncatedOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperplane Arrangements, Chambers, and Generic Segment Walks over `ℚ`

This module develops the pure-`ℚ` hyperplane arrangement geometry needed for the formal cluster
scattering diagram:

1. Primitive nonzero exponent vectors `primVecs I L`, unique primitive factorization, and
   non-proportionality of distinct primitive vectors.
2. Realizable sign vectors `Chamber A d`, open convex cones `ConeCond` / `InCone`, wall adjacency
   `Adjacent` / `AdjacentSymm`, and rational hyperplane avoidance / small perturbations.
3. Chamber walks `ChamberPath A d C σ₁ σ₂`, generic straight-line walks `walkSeg` / `segPath`,
   cone connectedness (`exists_chamberPath_inCone`), and nontrivial chamber witnesses.

## Main declarations

- `TauCeti.toRatVec`, `TauCeti.dotQ`, `TauCeti.IsPrimVec`, `TauCeti.primVecs`,
  `TauCeti.exists_primVec_of_ne_zero`, `TauCeti.primVec_unique`, `TauCeti.primVec_not_parallel`,
  `TauCeti.primVec_linear_comb_ne_zero`: primitive exponent vectors and linear independence.
- `TauCeti.Chamber`, `TauCeti.InChamber`, `TauCeti.chamberOfPoint`, `TauCeti.restrictChamber`,
  `TauCeti.posChamber`, `TauCeti.Adjacent`, `TauCeti.AdjacentSymm`, `TauCeti.ConeCond`,
  `TauCeti.InCone`: realizable chambers, wall adjacency, and open convex cones.
- `TauCeti.exists_wall_point_of_adjacent`, `TauCeti.exists_adjacent_of_wall_point`,
  `TauCeti.exists_avoid_linear_subspace`, `TauCeti.exists_avoid_linear`,
  `TauCeti.exists_small_perturb`: wall-point straddling and rational hyperplane avoidance.
- `TauCeti.ChamberPath`, `TauCeti.pathWalls`, `TauCeti.pathSum`, `TauCeti.pathProd`,
  `TauCeti.ChamberPath.append`, `TauCeti.ChamberPath.reverse`, `TauCeti.SegGeneric`,
  `TauCeti.crossTime`, `TauCeti.walkSeg`, `TauCeti.segWalls`, `TauCeti.segPath`,
  `TauCeti.exists_segGeneric_perturb_finset`, `TauCeti.exists_chamberPath_inCone`:
  chamber walks, generic segment galleries, and open-cone connectivity.
- `TauCeti.Chamber.nontrivial_of_nonempty`: non-vacuity witness showing `Chamber A d` is nontrivial
  when `A` contains a nonzero vector and `∀ i, 0 < d i`.
-/

@[expose] public section

namespace TauCeti

section HyperplaneChamberSection

/-! ### 1. Primitive Nonzero Exponent Vectors -/

/-- Cast a natural exponent vector `n : I → ℕ` to a rational vector `I → ℚ`. -/
def toRatVec {I : Type*} (n : I → ℕ) : I → ℚ := fun i ↦ (n i : ℚ)

@[simp] theorem toRatVec_apply {I : Type*} (n : I → ℕ) (i : I) :
    toRatVec n i = (n i : ℚ) := rfl

@[simp] theorem toRatVec_zero {I : Type*} : toRatVec (0 : I → ℕ) = 0 := by
  ext i; simp

@[simp] theorem toRatVec_add {I : Type*} (a b : I → ℕ) :
    toRatVec (a + b) = toRatVec a + toRatVec b := by
  ext i; simp

/-- `toRatVec` commutes with `ℕ`-scalar multiplication. -/
theorem toRatVec_smul {I : Type*} (r : ℕ) (a : I → ℕ) :
    toRatVec (r • a) = (r : ℚ) • toRatVec a := by
  ext i; simp

/-- `toRatVec` maps a standard basis vector `Pi.single k 1` to `Pi.single k 1` over `ℚ`. -/
theorem toRatVec_single {I : Type*} [DecidableEq I] (k : I) :
    toRatVec (Pi.single k 1 : I → ℕ) = Pi.single k 1 := by
  ext i; by_cases hi : i = k <;> simp [hi]

/-- Rational weighted dot product `⟨a, q⟩_d` for `a : I → ℕ` and `q : I → ℚ`. -/
def dotQ {I : Type*} [Fintype I] (d : I → ℤ) (a : I → ℕ) (q : I → ℚ) : ℚ :=
  weightedDotQ d (toRatVec a) q

/-- Definitional expansion of `dotQ` as a weighted sum over `I`. -/
theorem dotQ_def {I : Type*} [Fintype I] (d : I → ℤ) (a : I → ℕ) (q : I → ℚ) :
    dotQ d a q = ∑ i : I, (d i : ℚ) * (a i : ℚ) * q i := rfl

/-- `dotQ d a q` equals `weightedDotQ d (toRatVec a) q`. -/
theorem dotQ_eq_weightedDotQ {I : Type*} [Fintype I] (d : I → ℤ) (a : I → ℕ) (q : I → ℚ) :
    dotQ d a q = weightedDotQ d (toRatVec a) q := rfl

@[simp] theorem dotQ_add_right {I : Type*} [Fintype I] (d : I → ℤ) (a : I → ℕ) (q₁ q₂ : I → ℚ) :
    dotQ d a (q₁ + q₂) = dotQ d a q₁ + dotQ d a q₂ :=
  weightedDotQ_add_right d (toRatVec a) q₁ q₂

@[simp] theorem dotQ_sub_right {I : Type*} [Fintype I] (d : I → ℤ) (a : I → ℕ) (q₁ q₂ : I → ℚ) :
    dotQ d a (q₁ - q₂) = dotQ d a q₁ - dotQ d a q₂ := by
  simp only [dotQ, sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right]

/-- Right `ℚ`-homogeneity of `dotQ d a`. -/
theorem dotQ_smul_right {I : Type*} [Fintype I] (d : I → ℤ) (a : I → ℕ) (c : ℚ) (q : I → ℚ) :
    dotQ d a (c • q) = c * dotQ d a q :=
  weightedDotQ_smul_right d c (toRatVec a) q

/-- Left `ℕ`-homogeneity of `dotQ d · q`. -/
theorem dotQ_smul_left {I : Type*} [Fintype I] (d : I → ℤ) (r : ℕ) (a : I → ℕ) (q : I → ℚ) :
    dotQ d (r • a) q = (r : ℚ) * dotQ d a q := by
  rw [dotQ, toRatVec_smul, weightedDotQ_smul_left]; rfl

/-- Evaluation of `dotQ d` on a standard basis vector `Pi.single k 1`. -/
theorem dotQ_single {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℤ) (k : I) (q : I → ℚ) :
    dotQ d (Pi.single k 1) q = (d k : ℚ) * q k := by
  simp [dotQ, toRatVec_single]

/-- `dotQ d a q` is strictly positive when `d`, `q` have positive entries and `a ≠ 0`. -/
theorem dotQ_pos_of_pos_coords {I : Type*} [Fintype I] {d : I → ℤ} (hd : ∀ i, 0 < d i)
    {a : I → ℕ} (ha : a ≠ 0) {q : I → ℚ} (hq : ∀ i, 0 < q i) :
    0 < dotQ d a q := by
  have hex : ∃ k : I, a k ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  obtain ⟨k, hk⟩ := hex
  rw [dotQ_def]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · have hdi : (0 : ℚ) < (d i : ℚ) := by exact_mod_cast hd i
    exact mul_nonneg (mul_nonneg hdi.le (Nat.cast_nonneg _)) (hq i).le
  · have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hd k
    have hak : (0 : ℚ) < (a k : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    exact mul_pos (mul_pos hdk hak) (hq k)

/-- `dotQ d a (fun _ ↦ 1)` is strictly positive for positive `d` and nonzero `a`. -/
theorem dotQ_ones_pos {I : Type*} [Fintype I] {d : I → ℤ} (hd : ∀ i, 0 < d i)
    {a : I → ℕ} (ha : a ≠ 0) :
    0 < dotQ d a (fun _ ↦ (1 : ℚ)) :=
  dotQ_pos_of_pos_coords hd ha (fun _ ↦ zero_lt_one)

/-- A natural exponent vector is primitive if it is nonzero and its entries have gcd `1`. -/
def IsPrimVec {I : Type*} [Fintype I] (n : I → ℕ) : Prop :=
  n ≠ 0 ∧ Finset.univ.gcd n = 1

/-- Finite set of primitive nonzero exponent vectors of degree at most `L`. -/
def primVecs (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) : Finset (I → ℕ) :=
  (degFinset L).filter (fun n ↦ n ≠ 0 ∧ Finset.univ.gcd n = 1)

/-- Membership in `primVecs I L` means degree at most `L` and primitivity. -/
theorem mem_primVecs {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} {a : I → ℕ} :
    a ∈ primVecs I L ↔ expDeg a ≤ L ∧ IsPrimVec a := by
  simp [primVecs, IsPrimVec]

/-- Monotonicity of `primVecs I L` in the degree bound `L`. -/
theorem primVecs_mono {I : Type*} [Fintype I] [DecidableEq I] {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    primVecs I L₁ ⊆ primVecs I L₂ := by
  intro a ha
  rw [mem_primVecs] at ha ⊢
  exact ⟨le_trans ha.1 h, ha.2⟩

/-- Every standard basis vector `Pi.single k 1` is primitive. -/
theorem isPrimVec_single {I : Type*} [Fintype I] [DecidableEq I] (k : I) :
    IsPrimVec (Pi.single k 1 : I → ℕ) := by
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congr_fun h0 k
    simp at h
  · apply Nat.eq_one_of_dvd_one
    have hdvd := Finset.gcd_dvd (s := (Finset.univ : Finset I))
      (f := (Pi.single k 1 : I → ℕ)) (Finset.mem_univ k)
    simpa using hdvd

/-- Every standard basis vector `Pi.single k 1` lies in `primVecs I L` for `1 ≤ L`. -/
theorem single_mem_primVecs {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} (hL : 1 ≤ L) (k : I) :
    (Pi.single k 1 : I → ℕ) ∈ primVecs I L := by
  rw [mem_primVecs]
  refine ⟨?_, isPrimVec_single k⟩
  have hdeg : expDeg (Pi.single k 1 : I → ℕ) = 1 := by simp [expDeg_def]
  omega

/-- Coordinatewise `gcd` pulls out `ℕ`-scalar multiples. -/
theorem gcd_smul_natVec {I : Type*} [Fintype I] (r : ℕ) (a : I → ℕ) :
    Finset.univ.gcd (r • a) = r * Finset.univ.gcd a := by
  classical
  suffices h : ∀ s : Finset I, s.gcd (r • a) = r * s.gcd a from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]
    exact Nat.gcd_mul_left r (a i) (s.gcd a)

/-- Every nonzero `n : I → ℕ` factors as `r • a` with `a` primitive, `1 ≤ r`, and `|a| ≤ |n|`. -/
theorem exists_primVec_of_ne_zero {I : Type*} [Fintype I] {n : I → ℕ} (hn : n ≠ 0) :
    ∃ a : I → ℕ, ∃ r : ℕ, IsPrimVec a ∧ 1 ≤ r ∧ n = r • a ∧ expDeg a ≤ expDeg n := by
  set r : ℕ := Finset.univ.gcd n
  have hr0 : r ≠ 0 := by
    intro h0
    apply hn
    ext i
    have hdvd : r ∣ n i := Finset.gcd_dvd (Finset.mem_univ i)
    rw [h0, zero_dvd_iff] at hdvd
    exact hdvd
  set a : I → ℕ := fun i ↦ n i / r
  have hra : n = r • a := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, a]
    exact (Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm
  have hga : Finset.univ.gcd a = 1 := by
    have hmul : r * Finset.univ.gcd a = r * 1 := by
      rw [← gcd_smul_natVec, ← hra, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) hmul
  have ha0 : a ≠ 0 := by
    intro h0
    apply hn
    rw [hra, h0, smul_zero]
  have hdeg : expDeg a ≤ expDeg n := by
    rw [expDeg_def, expDeg_def]
    refine Finset.sum_le_sum fun i _ ↦ Nat.div_le_self _ _
  exact ⟨a, r, ⟨ha0, hga⟩, Nat.pos_of_ne_zero hr0, hra, hdeg⟩

/-- Uniqueness of primitive factorization `r₁ • a₁ = r₂ • a₂` for `1 ≤ r₁`. -/
theorem primVec_unique {I : Type*} [Fintype I] {a₁ a₂ : I → ℕ} {r₁ r₂ : ℕ}
    (h₁ : IsPrimVec a₁) (h₂ : IsPrimVec a₂) (hr₁ : 1 ≤ r₁) (heq : r₁ • a₁ = r₂ • a₂) :
    a₁ = a₂ ∧ r₁ = r₂ := by
  have hg := congrArg (fun x : I → ℕ ↦ Finset.univ.gcd x) heq
  rw [gcd_smul_natVec, gcd_smul_natVec, h₁.2, h₂.2, mul_one, mul_one] at hg
  subst hg
  refine ⟨?_, rfl⟩
  ext i
  have hi := congr_fun heq i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  exact Nat.eq_of_mul_eq_mul_left hr₁ hi

/-- Distinct primitive vectors are not rational scalar multiples of each other. -/
theorem primVec_not_parallel {I : Type*} [Fintype I] {a₁ a₂ : I → ℕ}
    (h₁ : IsPrimVec a₁) (h₂ : IsPrimVec a₂) (hne : a₁ ≠ a₂) (q : ℚ) :
    toRatVec a₁ ≠ q • toRatVec a₂ := by
  intro heq
  have hex : ∃ k : I, a₁ k ≠ 0 := by
    by_contra h; push Not at h; exact h₁.1 (funext h)
  obtain ⟨k, hk⟩ := hex
  have hqk : (a₁ k : ℚ) = q * (a₂ k : ℚ) := by
    simpa [toRatVec_apply] using congr_fun heq k
  have hqpos : 0 < q := by
    have ha1k : (0 : ℚ) < (a₁ k : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have ha2k : (0 : ℚ) ≤ (a₂ k : ℚ) := Nat.cast_nonneg _
    nlinarith
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hqpos
  have hden_pos : 0 < q.den := q.pos
  have hnat : q.den • a₁ = q.num.toNat • a₂ := by
    ext i
    have hi : (a₁ i : ℚ) = q * (a₂ i : ℚ) := by
      simpa [toRatVec_apply] using congr_fun heq i
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
    have hmulq : (q.den : ℚ) * q = (q.num : ℚ) := by
      calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
            rw [Rat.num_div_den]
        _ = (q.num : ℚ) := mul_div_cancel₀ _ hden0
    have hmul : (q.den : ℚ) * (a₁ i : ℚ) = (q.num : ℚ) * (a₂ i : ℚ) := by
      calc (q.den : ℚ) * (a₁ i : ℚ) = (q.den : ℚ) * (q * (a₂ i : ℚ)) := by rw [hi]
        _ = ((q.den : ℚ) * q) * (a₂ i : ℚ) := by ring
        _ = (q.num : ℚ) * (a₂ i : ℚ) := by rw [hmulq]
    have hnum_eq : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum_pos)
    rw [← hnum_eq] at hmul
    exact_mod_cast hmul
  exact hne (primVec_unique h₁ h₂ hden_pos hnat).1

/-- Any nontrivial rational linear combination of two distinct primitive vectors is nonzero. -/
theorem primVec_linear_comb_ne_zero {I : Type*} [Fintype I] {a₁ a₂ : I → ℕ}
    (h₁ : IsPrimVec a₁) (h₂ : IsPrimVec a₂) (hne : a₁ ≠ a₂) {c₁ c₂ : ℚ}
    (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    c₁ • toRatVec a₁ + c₂ • toRatVec a₂ ≠ 0 := by
  intro h0
  rcases hc with hc₁ | hc₂
  · apply primVec_not_parallel h₁ h₂ hne (-(c₂ / c₁))
    ext i
    have hi := congr_fun h0 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    field_simp
    linarith
  · apply primVec_not_parallel h₂ h₁ hne.symm (-(c₁ / c₂))
    ext i
    have hi := congr_fun h0 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    field_simp
    linarith

/-! ### 2. Chambers, Open Convex Cones, Adjacency, and Rational Perturbations -/

/-- A chamber of the hyperplane arrangement `{a^⊥ | a ∈ A}` with respect to `weightedDotQ d`,
represented as a realizable sign vector `(I → ℕ) → Bool` vanishing outside `A`. -/
structure Chamber {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ) where
  /-- Sign assignment (`true` for `+`, `false` for `-`, and `false` outside `A`). -/
  sign : (I → ℕ) → Bool
  /-- Existence of a rational point witnessing `sign` strictly off every hyperplane in `A`. -/
  realizable : ∃ q : I → ℚ, (∀ a ∈ A, dotQ d a q ≠ 0) ∧
    ∀ a, sign a = if a ∈ A then decide (0 < dotQ d a q) else false

/-- Every chamber assigns sign `false` to exponent vectors outside `A`. -/
theorem Chamber.sign_of_notMem {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    (σ : Chamber A d) {a : I → ℕ} (ha : a ∉ A) : σ.sign a = false := by
  obtain ⟨_, _, hsign⟩ := σ.realizable
  simp [hsign a, ha]

/-- Extensionality for chambers: agreement on all hyperplanes `a ∈ A` implies equality. -/
@[ext] theorem Chamber.ext {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {σ₁ σ₂ : Chamber A d} (h : ∀ a ∈ A, σ₁.sign a = σ₂.sign a) : σ₁ = σ₂ := by
  cases σ₁ with
  | mk s₁ r₁ =>
    cases σ₂ with
    | mk s₂ r₂ =>
      congr 1
      ext a
      by_cases ha : a ∈ A
      · exact h a ha
      · obtain ⟨_, _, h1⟩ := r₁
        obtain ⟨_, _, h2⟩ := r₂
        simp [h1 a, h2 a, ha]

/-- A rational point `q` lies in the open chamber `σ` if every `a ∈ A` has the strict sign
prescribed by `σ.sign a`. -/
def InChamber {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (σ : Chamber A d) (q : I → ℚ) : Prop :=
  ∀ a ∈ A, if σ.sign a then 0 < dotQ d a q else dotQ d a q < 0

/-- Any point in a chamber avoids every hyperplane `a ∈ A`. -/
theorem inChamber_ne_zero {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {σ : Chamber A d} {q : I → ℚ} (hq : InChamber A d σ q) {a : I → ℕ} (ha : a ∈ A) :
    dotQ d a q ≠ 0 := by
  have h := hq a ha
  cases hs : σ.sign a <;> simp [hs] at h <;> linarith

/-- The sign of `σ` at `a ∈ A` agrees with `decide (0 < dotQ d a q)` for any `q` in `σ`. -/
theorem inChamber_sign_eq {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {σ : Chamber A d} {q : I → ℚ} (hq : InChamber A d σ q) {a : I → ℕ} (ha : a ∈ A) :
    σ.sign a = decide (0 < dotQ d a q) := by
  have h := hq a ha
  cases hs : σ.sign a
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    simp [not_lt.mpr h.le]
  · simp only [hs, ↓reduceIte] at h
    simp [h]

/-- The unique chamber containing a rational point `q` off every hyperplane in `A`. -/
def chamberOfPoint {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ) {q : I → ℚ}
    (hq : ∀ a ∈ A, dotQ d a q ≠ 0) : Chamber A d where
  sign a := if a ∈ A then decide (0 < dotQ d a q) else false
  realizable := ⟨q, hq, fun _ ↦ rfl⟩

@[simp] theorem chamberOfPoint_sign {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {q : I → ℚ} (hq : ∀ a ∈ A, dotQ d a q ≠ 0) {a : I → ℕ} (ha : a ∈ A) :
    (chamberOfPoint A d hq).sign a = decide (0 < dotQ d a q) := by
  simp [chamberOfPoint, ha]

/-- Every off-wall point `q` lies in its associated chamber `chamberOfPoint A d hq`. -/
theorem inChamber_chamberOfPoint {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {q : I → ℚ} (hq : ∀ a ∈ A, dotQ d a q ≠ 0) :
    InChamber A d (chamberOfPoint A d hq) q := by
  intro a ha
  rw [chamberOfPoint_sign hq ha]
  by_cases hpos : 0 < dotQ d a q
  · simp [hpos]
  · have hne := hq a ha
    have hlt : dotQ d a q < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    simp [hpos, hlt]

/-- A chamber `σ` containing `q` equals `chamberOfPoint A d` at `q`. -/
theorem eq_chamberOfPoint_of_inChamber {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {σ : Chamber A d} {q : I → ℚ} (hq : InChamber A d σ q) :
    σ = chamberOfPoint A d (fun _ ha ↦ inChamber_ne_zero hq ha) := by
  ext a ha
  rw [chamberOfPoint_sign _ ha, inChamber_sign_eq hq ha]

/-- Distinct chambers are disjoint: two chambers sharing a rational point are equal. -/
theorem eq_of_inChamber {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {σ₁ σ₂ : Chamber A d} {q : I → ℚ}
    (h₁ : InChamber A d σ₁ q) (h₂ : InChamber A d σ₂ q) : σ₁ = σ₂ := by
  rw [eq_chamberOfPoint_of_inChamber h₁, eq_chamberOfPoint_of_inChamber h₂]

/-- Every chamber contains at least one rational witness point. -/
theorem exists_point_inChamber {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    (σ : Chamber A d) : ∃ q : I → ℚ, InChamber A d σ q := by
  obtain ⟨q, hne, hsign⟩ := σ.realizable
  refine ⟨q, fun a ha ↦ ?_⟩
  rw [hsign a]
  simp only [ha, ↓reduceIte]
  by_cases hpos : 0 < dotQ d a q
  · simp [hpos]
  · have hlt : dotQ d a q < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hne a ha)
    simp [hpos, hlt]

/-- Restrict a chamber from a finer arrangement `A₂` to a coarser arrangement `A₁ ⊆ A₂`. -/
def restrictChamber {I : Type*} [Fintype I] {A₁ A₂ : Finset (I → ℕ)} {d : I → ℤ}
    (hsub : A₁ ⊆ A₂) (σ : Chamber A₂ d) : Chamber A₁ d where
  sign a := if a ∈ A₁ then σ.sign a else false
  realizable := by
    obtain ⟨q, hne, hsign⟩ := σ.realizable
    refine ⟨q, fun a ha ↦ hne a (hsub ha), fun a ↦ ?_⟩
    by_cases ha : a ∈ A₁
    · simp [ha, hsign a, hsub ha]
    · simp [ha]

@[simp] theorem restrictChamber_sign {I : Type*} [Fintype I] {A₁ A₂ : Finset (I → ℕ)} {d : I → ℤ}
    (hsub : A₁ ⊆ A₂) (σ : Chamber A₂ d) {a : I → ℕ} (ha : a ∈ A₁) :
    (restrictChamber hsub σ).sign a = σ.sign a := by
  simp [restrictChamber, ha]

/-- Any point in `σ` also lies in its restriction `restrictChamber hsub σ`. -/
theorem inChamber_restrictChamber {I : Type*} [Fintype I] {A₁ A₂ : Finset (I → ℕ)} {d : I → ℤ}
    (hsub : A₁ ⊆ A₂) {σ : Chamber A₂ d} {q : I → ℚ} (hq : InChamber A₂ d σ q) :
    InChamber A₁ d (restrictChamber hsub σ) q := by
  intro a ha
  rw [restrictChamber_sign hsub σ ha]
  exact hq a (hsub ha)

/-- The positive chamber `𝒞^+` where every `a ∈ A` is positive (witnessed by `fun _ ↦ 1`). -/
def posChamber {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (hd : ∀ i, 0 < d i) (hA : ∀ a ∈ A, a ≠ 0) : Chamber A d :=
  chamberOfPoint A d (fun a ha ↦ (dotQ_ones_pos hd (hA a ha)).ne')

@[simp] theorem posChamber_sign {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    (hd : ∀ i, 0 < d i) (hA : ∀ a ∈ A, a ≠ 0) {a : I → ℕ} (ha : a ∈ A) :
    (posChamber A d hd hA).sign a = true := by
  rw [posChamber, chamberOfPoint_sign _ ha]
  simp [dotQ_ones_pos hd (hA a ha)]

/-- Restricting the positive chamber on `A₂` to `A₁ ⊆ A₂` yields the positive chamber on `A₁`. -/
theorem restrictChamber_posChamber {I : Type*} [Fintype I] {A₁ A₂ : Finset (I → ℕ)} {d : I → ℤ}
    (hsub : A₁ ⊆ A₂) (hd : ∀ i, 0 < d i) (hA₂ : ∀ a ∈ A₂, a ≠ 0) :
    restrictChamber hsub (posChamber A₂ d hd hA₂) =
      posChamber A₁ d hd (fun a ha ↦ hA₂ a (hsub ha)) := by
  ext a ha
  rw [restrictChamber_sign hsub _ ha, posChamber_sign hd hA₂ (hsub ha), posChamber_sign]
  exact ha

/-- Oriented adjacency across `a₀`: `σ₁` is on the `+` side (`σ₁.sign a₀ = true`), `σ₂` is on
the `-` side (`σ₂.sign a₀ = false`), and they agree on all other hyperplanes in `A`. -/
def Adjacent {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (a₀ : I → ℕ) (σ₁ σ₂ : Chamber A d) : Prop :=
  a₀ ∈ A ∧ σ₁.sign a₀ = true ∧ σ₂.sign a₀ = false ∧
    ∀ a ∈ A, a ≠ a₀ → σ₁.sign a = σ₂.sign a

/-- Unoriented adjacency across `a₀`. -/
def AdjacentSymm {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (a₀ : I → ℕ) (σ₁ σ₂ : Chamber A d) : Prop :=
  Adjacent A d a₀ σ₁ σ₂ ∨ Adjacent A d a₀ σ₂ σ₁

/-- Symmetry of `AdjacentSymm`. -/
theorem adjacentSymm_symm {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {a₀ : I → ℕ} {σ₁ σ₂ : Chamber A d} (h : AdjacentSymm A d a₀ σ₁ σ₂) :
    AdjacentSymm A d a₀ σ₂ σ₁ :=
  h.symm

/-- The separating wall of an unoriented adjacency belongs to `A`. -/
theorem adjacentSymm_mem {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {a₀ : I → ℕ} {σ₁ σ₂ : Chamber A d} (h : AdjacentSymm A d a₀ σ₁ σ₂) : a₀ ∈ A := by
  rcases h with h | h <;> exact h.1

/-- Uniqueness of the separating wall between two adjacent chambers. -/
theorem adjacentSymm_unique_wall {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {a₁ a₂ : I → ℕ} {σ₁ σ₂ : Chamber A d}
    (h₁ : AdjacentSymm A d a₁ σ₁ σ₂) (h₂ : AdjacentSymm A d a₂ σ₁ σ₂) : a₁ = a₂ := by
  by_contra hne
  have heq : σ₁.sign a₁ = σ₂.sign a₁ := by
    rcases h₂ with h2 | h2
    · exact h2.2.2.2 a₁ (adjacentSymm_mem h₁) hne
    · exact (h2.2.2.2 a₁ (adjacentSymm_mem h₁) hne).symm
  rcases h₁ with h1 | h1
  · rw [h1.2.1, h1.2.2.1] at heq; exact Bool.noConfusion heq
  · rw [h1.2.1, h1.2.2.1] at heq; exact Bool.noConfusion heq

/-- Uniqueness of the neighbor chamber across a fixed wall `a₀`. -/
theorem adjacentSymm_eq_right {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {a₀ : I → ℕ} {σ₁ σ₂ σ₂' : Chamber A d}
    (h₁ : AdjacentSymm A d a₀ σ₁ σ₂) (h₂ : AdjacentSymm A d a₀ σ₁ σ₂') : σ₂ = σ₂' := by
  ext a ha
  by_cases ha0 : a = a₀
  · subst ha0
    rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
    · rw [h1.2.2.1, h2.2.2.1]
    · exact absurd (h1.2.1.symm.trans h2.2.2.1) (by decide)
    · exact absurd (h1.2.2.1.symm.trans h2.2.1) (by decide)
    · rw [h1.2.1, h2.2.1]
  · rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
    · rw [← h1.2.2.2 a ha ha0, h2.2.2.2 a ha ha0]
    · rw [← h1.2.2.2 a ha ha0, ← h2.2.2.2 a ha ha0]
    · rw [h1.2.2.2 a ha ha0, h2.2.2.2 a ha ha0]
    · rw [h1.2.2.2 a ha ha0, ← h2.2.2.2 a ha ha0]

/-- Open convex cone condition defined by a finite set of strict linear inequalities. -/
def ConeCond {I : Type*} [Fintype I] (C : Finset (I → ℚ)) (d : I → ℤ) (q : I → ℚ) : Prop :=
  ∀ c ∈ C, 0 < weightedDotQ d c q

/-- A chamber meets the open convex cone `ConeCond C d`. -/
def InCone {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) (σ : Chamber A d) : Prop :=
  ∃ q : I → ℚ, InChamber A d σ q ∧ ConeCond C d q

/-- Convexity of the open cone `ConeCond C d` along rational segments. -/
theorem coneCond_convex {I : Type*} [Fintype I] {C : Finset (I → ℚ)} {d : I → ℤ}
    {q₁ q₂ : I → ℚ} (h₁ : ConeCond C d q₁) (h₂ : ConeCond C d q₂)
    {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ConeCond C d ((1 - t) • q₁ + t • q₂) := by
  intro c hc
  rw [weightedDotQ_add_right, weightedDotQ_smul_right, weightedDotQ_smul_right]
  have h1c := h₁ c hc
  have h2c := h₂ c hc
  by_cases ht : t = 0
  · subst ht; simpa using h1c
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h1t : 0 ≤ 1 - t := by linarith
    nlinarith

/-- Convexity of an open chamber `InChamber A d σ` along rational segments. -/
theorem inChamber_convex {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {σ : Chamber A d} {q₁ q₂ : I → ℚ} (h₁ : InChamber A d σ q₁) (h₂ : InChamber A d σ q₂)
    {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InChamber A d σ ((1 - t) • q₁ + t • q₂) := by
  intro a ha
  have h1a := h₁ a ha
  have h2a := h₂ a ha
  rw [dotQ_add_right, dotQ_smul_right, dotQ_smul_right]
  cases hs : σ.sign a <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1a h2a ⊢
  · by_cases ht : t = 0
    · subst ht; simpa using h1a
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith
  · by_cases ht : t = 0
    · subst ht; simpa using h1a
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith

/-- Uniform positive rational step `ε > 0` satisfying `ε * |den x| < num x` for all `x ∈ S`. -/
theorem exists_small_pos_for_bounds {α : Type*} (S : Finset α) (num den : α → ℚ)
    (hnum : ∀ x ∈ S, 0 < num x) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ x ∈ S, ε * |den x| < num x := by
  set D : ℚ := 1 + ∑ x ∈ S, (|den x| + 1) / num x
  have hsum_nonneg : 0 ≤ ∑ x ∈ S, (|den x| + 1) / num x :=
    Finset.sum_nonneg fun x hx ↦ div_nonneg (by linarith [abs_nonneg (den x)]) (hnum x hx).le
  have hD : 0 < D := by linarith
  refine ⟨D⁻¹, inv_pos.mpr hD, fun x hx ↦ ?_⟩
  have hterm : (|den x| + 1) / num x ≤ ∑ y ∈ S, (|den y| + 1) / num y :=
    Finset.single_le_sum
      (fun y hy ↦ div_nonneg (by linarith [abs_nonneg (den y)]) (hnum y hy).le) hx
  have hlt : |den x| / num x < D := by
    have h1 : |den x| / num x < (|den x| + 1) / num x :=
      div_lt_div_of_pos_right (by linarith) (hnum x hx)
    linarith
  have hmul := (div_lt_iff₀ (hnum x hx)).mp hlt
  calc D⁻¹ * |den x| < D⁻¹ * (D * num x) := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hD)
    _ = num x := by field_simp

/-- Two adjacent chambers in `InCone A d C` share a rational point on their common wall `a₀^⊥`
inside `ConeCond C d` avoiding all other walls in `A`. -/
theorem exists_wall_point_of_adjacent {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {a₀ : I → ℕ} {σ₁ σ₂ : Chamber A d}
    (hadj : Adjacent A d a₀ σ₁ σ₂) (h₁ : InCone A d C σ₁) (h₂ : InCone A d C σ₂) :
    ∃ q₀ : I → ℚ, ConeCond C d q₀ ∧ dotQ d a₀ q₀ = 0 ∧
      ∀ a ∈ A, a ≠ a₀ → if σ₁.sign a then 0 < dotQ d a q₀ else dotQ d a q₀ < 0 := by
  obtain ⟨q₁, hq₁, hc₁⟩ := h₁
  obtain ⟨q₂, hq₂, hc₂⟩ := h₂
  have hp1 : 0 < dotQ d a₀ q₁ := by
    have h := hq₁ a₀ hadj.1
    simpa [hadj.2.1] using h
  have hp2 : dotQ d a₀ q₂ < 0 := by
    have h := hq₂ a₀ hadj.1
    simpa [hadj.2.2.1] using h
  set denom : ℚ := dotQ d a₀ q₁ - dotQ d a₀ q₂
  have hden : 0 < denom := by linarith
  set t : ℚ := dotQ d a₀ q₁ / denom
  have ht0 : 0 < t := div_pos hp1 hden
  have ht1 : t < 1 := by
    rw [div_lt_one hden]; linarith
  refine ⟨(1 - t) • q₁ + t • q₂, coneCond_convex hc₁ hc₂ ht0.le ht1.le, ?_, fun a ha hne ↦ ?_⟩
  · rw [dotQ_add_right, dotQ_smul_right, dotQ_smul_right]
    have hne0 : dotQ d a₀ q₁ - dotQ d a₀ q₂ ≠ 0 := hden.ne'
    simp only [t, denom]
    field_simp
    ring
  · have h1a := hq₁ a ha
    have h2a := hq₂ a ha
    rw [← hadj.2.2.2 a ha hne] at h2a
    rw [dotQ_add_right, dotQ_smul_right, dotQ_smul_right]
    cases hs : σ₁.sign a <;>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1a h2a ⊢ <;> nlinarith

/-- Straddling a generic wall point `q₀ ∈ a₀^⊥ ∩ ConeCond C d` produces an adjacent chamber pair
in `InCone A d C` inheriting all off-wall signs of `q₀`. -/
theorem exists_adjacent_of_wall_point {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} (hd : ∀ i, 0 < d i) {a₀ : I → ℕ} (ha₀ : a₀ ∈ A) (ha₀_ne : a₀ ≠ 0)
    {q₀ : I → ℚ} (hc₀ : ConeCond C d q₀) (hzero : dotQ d a₀ q₀ = 0)
    (hne : ∀ a ∈ A, a ≠ a₀ → dotQ d a q₀ ≠ 0) :
    ∃ σ₁ σ₂ : Chamber A d, Adjacent A d a₀ σ₁ σ₂ ∧ InCone A d C σ₁ ∧ InCone A d C σ₂ ∧
      ∀ a ∈ A, a ≠ a₀ → σ₁.sign a = decide (0 < dotQ d a q₀) := by
  set u : I → ℚ := fun _ ↦ 1
  have hu : 0 < dotQ d a₀ u := dotQ_ones_pos hd ha₀_ne
  obtain ⟨ε₁, hε₁, hb₁⟩ := exists_small_pos_for_bounds (A.erase a₀)
    (fun a ↦ |dotQ d a q₀|) (fun a ↦ dotQ d a u) (fun a ha ↦ by
      have ha' := Finset.mem_erase.mp ha
      exact abs_pos.mpr (hne a ha'.2 ha'.1))
  obtain ⟨ε₂, hε₂, hb₂⟩ := exists_small_pos_for_bounds C
    (fun c ↦ weightedDotQ d c q₀) (fun c ↦ weightedDotQ d c u) (fun c hc ↦ hc₀ c hc)
  set ε : ℚ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set q₁ : I → ℚ := q₀ + ε • u
  set q₂ : I → ℚ := q₀ - ε • u
  have hq₁_a₀ : 0 < dotQ d a₀ q₁ := by
    rw [dotQ_add_right, dotQ_smul_right, hzero, zero_add]; exact mul_pos hε hu
  have hq₂_a₀ : dotQ d a₀ q₂ < 0 := by
    rw [dotQ_sub_right, dotQ_smul_right, hzero, zero_sub]; linarith [mul_pos hε hu]
  have hsame : ∀ a ∈ A, a ≠ a₀ →
      (0 < dotQ d a q₀ → 0 < dotQ d a q₁ ∧ 0 < dotQ d a q₂) ∧
      (dotQ d a q₀ < 0 → dotQ d a q₁ < 0 ∧ dotQ d a q₂ < 0) := by
    intro a ha hne_a
    have hbd : ε * |dotQ d a u| < |dotQ d a q₀| :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
        (hb₁ a (Finset.mem_erase.mpr ⟨hne_a, ha⟩))
    have h1 : dotQ d a q₁ = dotQ d a q₀ + ε * dotQ d a u := by
      rw [dotQ_add_right, dotQ_smul_right]
    have h2 : dotQ d a q₂ = dotQ d a q₀ - ε * dotQ d a u := by
      rw [dotQ_sub_right, dotQ_smul_right]
    have hmul_abs : |ε * dotQ d a u| < |dotQ d a q₀| := by
      rw [abs_mul, abs_of_pos hε]; exact hbd
    have hbounds := abs_lt.mp hmul_abs
    constructor
    · intro hpos
      rw [abs_of_pos hpos] at hbounds
      constructor <;> linarith
    · intro hneg
      rw [abs_of_neg hneg] at hbounds
      constructor <;> linarith
  have hq₁_ne : ∀ a ∈ A, dotQ d a q₁ ≠ 0 := by
    intro a ha
    by_cases h : a = a₀
    · subst h; exact hq₁_a₀.ne'
    · rcases lt_or_gt_of_ne (hne a ha h) with hlt | hgt
      · exact ((hsame a ha h).2 hlt).1.ne
      · exact ((hsame a ha h).1 hgt).1.ne'
  have hq₂_ne : ∀ a ∈ A, dotQ d a q₂ ≠ 0 := by
    intro a ha
    by_cases h : a = a₀
    · subst h; exact hq₂_a₀.ne
    · rcases lt_or_gt_of_ne (hne a ha h) with hlt | hgt
      · exact ((hsame a ha h).2 hlt).2.ne
      · exact ((hsame a ha h).1 hgt).2.ne'
  have hc₁ : ConeCond C d q₁ := fun c hc ↦ by
    have hbd : ε * |weightedDotQ d c u| < weightedDotQ d c q₀ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)) (hb₂ c hc)
    have h1 : weightedDotQ d c q₁ = weightedDotQ d c q₀ + ε * weightedDotQ d c u := by
      simp only [q₁, weightedDotQ_add_right, weightedDotQ_smul_right]
    have habs : |ε * weightedDotQ d c u| < weightedDotQ d c q₀ := by
      rw [abs_mul, abs_of_pos hε]; exact hbd
    linarith [(abs_lt.mp habs).1]
  have hc₂ : ConeCond C d q₂ := fun c hc ↦ by
    have hbd : ε * |weightedDotQ d c u| < weightedDotQ d c q₀ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)) (hb₂ c hc)
    have h2 : weightedDotQ d c q₂ = weightedDotQ d c q₀ - ε * weightedDotQ d c u := by
      simp only [q₂, sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right,
        weightedDotQ_smul_right]
    have habs : |ε * weightedDotQ d c u| < weightedDotQ d c q₀ := by
      rw [abs_mul, abs_of_pos hε]; exact hbd
    linarith [(abs_lt.mp habs).2]
  set σ₁ := chamberOfPoint A d hq₁_ne
  set σ₂ := chamberOfPoint A d hq₂_ne
  refine ⟨σ₁, σ₂, ⟨ha₀, ?_, ?_, fun a ha hne_a ↦ ?_⟩,
    ⟨q₁, inChamber_chamberOfPoint hq₁_ne, hc₁⟩,
    ⟨q₂, inChamber_chamberOfPoint hq₂_ne, hc₂⟩, fun a ha hne_a ↦ ?_⟩
  · rw [chamberOfPoint_sign hq₁_ne ha₀]; simp [hq₁_a₀]
  · rw [chamberOfPoint_sign hq₂_ne ha₀]; simp [not_lt.mpr hq₂_a₀.le]
  · rw [chamberOfPoint_sign hq₁_ne ha, chamberOfPoint_sign hq₂_ne ha]
    rcases lt_or_gt_of_ne (hne a ha hne_a) with hlt | hgt
    · have h := (hsame a ha hne_a).2 hlt
      simp [not_lt.mpr h.1.le, not_lt.mpr h.2.le]
    · have h := (hsame a ha hne_a).1 hgt
      simp [h.1, h.2]
  · rw [chamberOfPoint_sign hq₁_ne ha]
    rcases lt_or_gt_of_ne (hne a ha hne_a) with hlt | hgt
    · have h := (hsame a ha hne_a).2 hlt
      simp [not_lt.mpr h.1.le, not_lt.mpr hlt.le]
    · have h := (hsame a ha hne_a).1 hgt
      simp [h.1, hgt]

/-- Hyperplane avoidance over `ℚ` inside a linear subspace: if every functional in `S` is
nonzero on `V`, then there exists `v ∈ V` avoiding all hyperplanes in `S`. -/
theorem exists_avoid_linear_subspace {I : Type*} [Fintype I] {d : I → ℤ}
    (V : Submodule ℚ (I → ℚ)) (S : Finset (I → ℚ))
    (hS : ∀ s ∈ S, ∃ u ∈ V, weightedDotQ d s u ≠ 0) :
    ∃ v ∈ V, ∀ s ∈ S, weightedDotQ d s v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, V.zero_mem, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert s₀ S _ ih =>
    obtain ⟨v, hvV, hv⟩ := ih (fun s hs ↦ hS s (Finset.mem_insert_of_mem hs))
    obtain ⟨u, huV, hu⟩ := hS s₀ (Finset.mem_insert_self s₀ S)
    let badRoot : (I → ℚ) → ℚ := fun s ↦ -(weightedDotQ d s v / weightedDotQ d s u)
    let badSet : Finset ℚ := (insert s₀ S).image badRoot
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badSet
    refine ⟨v + t • u, V.add_mem hvV (V.smul_mem t huV), fun s hs ↦ ?_⟩
    rw [weightedDotQ_add_right, weightedDotQ_smul_right]
    by_cases hsu : weightedDotQ d s u = 0
    · have hne : s ≠ s₀ := by intro h; subst h; exact hu hsu
      have hsS : s ∈ S := (Finset.mem_insert.mp hs).resolve_left hne
      rw [hsu, mul_zero, add_zero]
      exact hv s hsS
    · intro hzero
      apply ht
      refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
      simp only [badRoot]
      field_simp
      linarith

/-- Hyperplane avoidance over `ℚ`: any finite set `S` of nonzero vectors admits `v` avoiding
all hyperplanes `s^⊥` (`s ∈ S`) when `∀ i, 0 < d i`. -/
theorem exists_avoid_linear {I : Type*} [Fintype I] {d : I → ℤ}
    (hd : ∀ i, 0 < d i) (S : Finset (I → ℚ)) (hS : ∀ s ∈ S, s ≠ 0) :
    ∃ v : I → ℚ, ∀ s ∈ S, weightedDotQ d s v ≠ 0 := by
  classical
  obtain ⟨v, _, hv⟩ := exists_avoid_linear_subspace (d := d) (⊤ : Submodule ℚ (I → ℚ)) S
    fun s hs ↦ by
      have hex : ∃ k : I, s k ≠ 0 := by
        by_contra h; push Not at h; exact hS s hs (funext h)
      obtain ⟨k, hk⟩ := hex
      refine ⟨Pi.single k 1, Submodule.mem_top, ?_⟩
      rw [weightedDotQ_single_right, mul_one]
      exact mul_ne_zero (by exact_mod_cast (hd k).ne') hk
  exact ⟨v, hv⟩

/-- Small perturbation inside an open polyhedron preserving strict positivity on `P` while
avoiding all hyperplanes in `T`. -/
theorem exists_small_perturb {I : Type*} [Fintype I] {d : I → ℤ}
    (hd : ∀ i, 0 < d i) (x : I → ℚ) (P T : Finset (I → ℚ))
    (hP : ∀ p ∈ P, 0 < weightedDotQ d p x) (hT : ∀ t ∈ T, t ≠ 0) :
    ∃ x' : I → ℚ, (∀ p ∈ P, 0 < weightedDotQ d p x') ∧ (∀ t ∈ T, weightedDotQ d t x' ≠ 0) := by
  classical
  obtain ⟨v, hv⟩ := exists_avoid_linear hd T hT
  obtain ⟨ε₁, hε₁, hb₁⟩ := exists_small_pos_for_bounds P
    (fun p ↦ weightedDotQ d p x) (fun p ↦ weightedDotQ d p v) hP
  set Tne : Finset (I → ℚ) := T.filter (fun t ↦ weightedDotQ d t x ≠ 0)
  obtain ⟨ε₂, hε₂, hb₂⟩ := exists_small_pos_for_bounds Tne
    (fun t ↦ |weightedDotQ d t x|) (fun t ↦ weightedDotQ d t v)
    (fun t ht ↦ abs_pos.mpr (Finset.mem_filter.mp ht).2)
  set ε : ℚ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  refine ⟨x + ε • v, fun p hp ↦ ?_, fun t ht ↦ ?_⟩
  · rw [weightedDotQ_add_right, weightedDotQ_smul_right]
    have hbd : ε * |weightedDotQ d p v| < weightedDotQ d p x :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)) (hb₁ p hp)
    have habs : |ε * weightedDotQ d p v| < weightedDotQ d p x := by
      rw [abs_mul, abs_of_pos hε]; exact hbd
    linarith [(abs_lt.mp habs).1]
  · rw [weightedDotQ_add_right, weightedDotQ_smul_right]
    by_cases hx0 : weightedDotQ d t x = 0
    · rw [hx0, zero_add]; exact mul_ne_zero hε.ne' (hv t ht)
    · have hbd : ε * |weightedDotQ d t v| < |weightedDotQ d t x| :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
          (hb₂ t (Finset.mem_filter.mpr ⟨ht, hx0⟩))
      have habs : |ε * weightedDotQ d t v| < |weightedDotQ d t x| := by
        rw [abs_mul, abs_of_pos hε]; exact hbd
      intro hsum
      have heq : weightedDotQ d t x = -(ε * weightedDotQ d t v) := by linarith
      rw [heq, abs_neg] at habs
      exact lt_irrefl _ habs

/-! ### 3. Chamber Walks, Generic Straight-Line Segments, and Cone Connectedness -/

/-- A path of adjacent chambers inside the open convex cone `InCone A d C`. -/
inductive ChamberPath {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) : Chamber A d → Chamber A d → Type _ where
  /-- Empty path at a chamber in the cone. -/
  | nil (σ : Chamber A d) (hσ : InCone A d C σ) : ChamberPath A d C σ σ
  /-- Prepend a single wall crossing `σ₁ → σ₂` across `a₀`. -/
  | cons {σ₁ σ₂ σ₃ : Chamber A d} {a₀ : I → ℕ}
      (h₁ : InCone A d C σ₁) (hadj : AdjacentSymm A d a₀ σ₁ σ₂)
      (rest : ChamberPath A d C σ₂ σ₃) : ChamberPath A d C σ₁ σ₃

/-- List of walls crossed along a chamber path. -/
def pathWalls {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ} {C : Finset (I → ℚ)}
    {σ₁ σ₂ : Chamber A d} : ChamberPath A d C σ₁ σ₂ → List (I → ℕ)
  | .nil _ _ => []
  | .cons (a₀ := a₀) _ _ rest => a₀ :: pathWalls rest

/-- Sum of a 1-cochain `ω` along a chamber path. -/
def pathSum {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ} {C : Finset (I → ℚ)}
    (ω : Chamber A d → Chamber A d → ℚ) {σ₁ σ₂ : Chamber A d} :
    ChamberPath A d C σ₁ σ₂ → ℚ
  | .nil _ _ => 0
  | .cons (σ₁ := σ₁) (σ₂ := σ₂) _ _ rest => ω σ₁ σ₂ + pathSum ω rest

/-- Product of group-valued transitions along a chamber path. -/
def pathProd {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ} {C : Finset (I → ℚ)}
    {G : Type*} [Monoid G] (F : Chamber A d → Chamber A d → G) {σ₁ σ₂ : Chamber A d} :
    ChamberPath A d C σ₁ σ₂ → G
  | .nil _ _ => 1
  | .cons (σ₁ := σ₁) (σ₂ := σ₂) _ _ rest => F σ₁ σ₂ * pathProd F rest

@[simp] theorem pathWalls_nil {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} (σ : Chamber A d) (h : InCone A d C σ) :
    pathWalls (ChamberPath.nil σ h) = [] := rfl

@[simp] theorem pathWalls_cons {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {σ₁ σ₂ σ₃ : Chamber A d} {a₀ : I → ℕ}
    (h₁ : InCone A d C σ₁) (hadj : AdjacentSymm A d a₀ σ₁ σ₂)
    (rest : ChamberPath A d C σ₂ σ₃) :
    pathWalls (ChamberPath.cons h₁ hadj rest) = a₀ :: pathWalls rest := rfl

@[simp] theorem pathSum_nil {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} (ω : Chamber A d → Chamber A d → ℚ)
    (σ : Chamber A d) (h : InCone A d C σ) :
    pathSum ω (ChamberPath.nil σ h) = 0 := rfl

@[simp] theorem pathSum_cons {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} (ω : Chamber A d → Chamber A d → ℚ)
    {σ₁ σ₂ σ₃ : Chamber A d} {a₀ : I → ℕ}
    (h₁ : InCone A d C σ₁) (hadj : AdjacentSymm A d a₀ σ₁ σ₂)
    (rest : ChamberPath A d C σ₂ σ₃) :
    pathSum ω (ChamberPath.cons h₁ hadj rest) = ω σ₁ σ₂ + pathSum ω rest := rfl

@[simp] theorem pathProd_nil {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {G : Type*} [Monoid G] (F : Chamber A d → Chamber A d → G)
    (σ : Chamber A d) (h : InCone A d C σ) :
    pathProd F (ChamberPath.nil σ h) = 1 := rfl

@[simp] theorem pathProd_cons {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {G : Type*} [Monoid G] (F : Chamber A d → Chamber A d → G)
    {σ₁ σ₂ σ₃ : Chamber A d} {a₀ : I → ℕ}
    (h₁ : InCone A d C σ₁) (hadj : AdjacentSymm A d a₀ σ₁ σ₂)
    (rest : ChamberPath A d C σ₂ σ₃) :
    pathProd F (ChamberPath.cons h₁ hadj rest) = F σ₁ σ₂ * pathProd F rest := rfl

/-- Concatenation of chamber paths. -/
def ChamberPath.append {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {σ₁ σ₂ σ₃ : Chamber A d} :
    ChamberPath A d C σ₁ σ₂ → ChamberPath A d C σ₂ σ₃ → ChamberPath A d C σ₁ σ₃
  | .nil _ _, q => q
  | .cons h₁ hadj rest, q => .cons h₁ hadj (rest.append q)

/-- The terminal chamber of a `ChamberPath` lies in `InCone A d C`. -/
theorem ChamberPath.end_inCone {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {σ₁ σ₂ : Chamber A d} :
    ChamberPath A d C σ₁ σ₂ → InCone A d C σ₂
  | .nil _ h => h
  | .cons _ _ rest => rest.end_inCone

/-- The initial chamber of a `ChamberPath` lies in `InCone A d C`. -/
theorem ChamberPath.start_inCone {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {σ₁ σ₂ : Chamber A d} :
    ChamberPath A d C σ₁ σ₂ → InCone A d C σ₁
  | .nil _ h => h
  | .cons h₁ _ _ => h₁

/-- Reversal of a chamber path. -/
def ChamberPath.reverse {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {σ₁ σ₂ : Chamber A d} :
    ChamberPath A d C σ₁ σ₂ → ChamberPath A d C σ₂ σ₁
  | .nil σ h => .nil σ h
  | .cons (σ₁ := σ₁) h₁ hadj rest =>
    rest.reverse.append (.cons rest.start_inCone hadj.symm (.nil σ₁ h₁))

/-- Walls crossed along `p.append q` are the concatenation of those of `p` and `q`. -/
theorem pathWalls_append {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {σ₁ σ₂ σ₃ : Chamber A d}
    (p : ChamberPath A d C σ₁ σ₂) (q : ChamberPath A d C σ₂ σ₃) :
    pathWalls (p.append q) = pathWalls p ++ pathWalls q := by
  induction p with
  | nil _ _ => rfl
  | cons _ _ _ ih => simp [ChamberPath.append, pathWalls, ih]

/-- Reversing a chamber path reverses its list of crossed walls. -/
theorem pathWalls_reverse {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {σ₁ σ₂ : Chamber A d} (p : ChamberPath A d C σ₁ σ₂) :
    pathWalls p.reverse = (pathWalls p).reverse := by
  induction p with
  | nil _ _ => rfl
  | cons _ _ _ ih => simp [ChamberPath.reverse, pathWalls_append, pathWalls, ih]

/-- `pathSum ω` is additive under chamber-path concatenation. -/
theorem pathSum_append {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} (ω : Chamber A d → Chamber A d → ℚ) {σ₁ σ₂ σ₃ : Chamber A d}
    (p : ChamberPath A d C σ₁ σ₂) (q : ChamberPath A d C σ₂ σ₃) :
    pathSum ω (p.append q) = pathSum ω p + pathSum ω q := by
  induction p with
  | nil _ _ => simp [ChamberPath.append, pathSum]
  | cons _ _ _ ih => simp [ChamberPath.append, pathSum, ih, add_assoc]

/-- Reversing a path negates `pathSum ω` whenever `ω` is antisymmetric on adjacent cone pairs. -/
theorem pathSum_reverse {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {ω : Chamber A d → Chamber A d → ℚ}
    (hsym : ∀ σ₁ σ₂ a₀, InCone A d C σ₁ → InCone A d C σ₂ → AdjacentSymm A d a₀ σ₁ σ₂ →
      ω σ₂ σ₁ = -ω σ₁ σ₂)
    {σ₁ σ₂ : Chamber A d} (p : ChamberPath A d C σ₁ σ₂) :
    pathSum ω p.reverse = -pathSum ω p := by
  induction p with
  | nil _ _ => simp [ChamberPath.reverse, pathSum]
  | cons h₁ hadj rest ih =>
    simp only [ChamberPath.reverse, pathSum_append, ih, pathSum, add_zero,
      hsym _ _ _ h₁ rest.start_inCone hadj]
    ring

/-- `pathProd F` is multiplicative under chamber-path concatenation. -/
theorem pathProd_append {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {G : Type*} [Monoid G] (F : Chamber A d → Chamber A d → G)
    {σ₁ σ₂ σ₃ : Chamber A d}
    (p : ChamberPath A d C σ₁ σ₂) (q : ChamberPath A d C σ₂ σ₃) :
    pathProd F (p.append q) = pathProd F p * pathProd F q := by
  induction p with
  | nil _ _ => simp [ChamberPath.append, pathProd]
  | cons _ _ _ ih => simp [ChamberPath.append, pathProd, ih, mul_assoc]

/-- Path product of coboundary transitions `(Ψ s₁)⁻¹ * Ψ s₂` telescopes to `(Ψ σ₁)⁻¹ * Ψ σ₂`. -/
theorem pathProd_telescoping {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {G : Type*} [Group G] (Ψ : Chamber A d → G)
    {σ₁ σ₂ : Chamber A d} (p : ChamberPath A d C σ₁ σ₂) :
    pathProd (fun s₁ s₂ ↦ (Ψ s₁)⁻¹ * Ψ s₂) p = (Ψ σ₁)⁻¹ * Ψ σ₂ := by
  induction p with
  | nil _ _ => simp [pathProd]
  | cons _ _ _ ih => simp [pathProd, ih, mul_assoc]

/-- Two chamber paths with the same starting chamber and wall sequence have equal `pathSum`. -/
theorem pathSum_eq_of_pathWalls_eq {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} (ω : Chamber A d → Chamber A d → ℚ) {σ₁ σ₂ σ₂' : Chamber A d}
    (p₁ : ChamberPath A d C σ₁ σ₂) (p₂ : ChamberPath A d C σ₁ σ₂')
    (hw : pathWalls p₁ = pathWalls p₂) :
    pathSum ω p₁ = pathSum ω p₂ := by
  induction p₁ with
  | nil _ _ =>
    cases p₂ with
    | nil _ _ => rfl
    | cons _ _ _ => simp [pathWalls] at hw
  | cons _ hadj₁ rest₁ ih =>
    cases p₂ with
    | nil _ _ => simp [pathWalls] at hw
    | cons _ hadj₂ rest₂ =>
      simp only [pathWalls, List.cons.injEq] at hw
      obtain ⟨rfl, hrest⟩ := hw
      have hmid := adjacentSymm_eq_right hadj₁ hadj₂
      subst hmid
      simp only [pathSum, ih rest₂ hrest]

/-- A straight line segment `[q₁, q₂]` is generic for `A` if its endpoints avoid all walls in `A`
and no two distinct walls in `A` intersect the line through `q₁, q₂` at the same point. -/
def SegGeneric {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (q₁ q₂ : I → ℚ) : Prop :=
  (∀ a ∈ A, dotQ d a q₁ ≠ 0) ∧ (∀ a ∈ A, dotQ d a q₂ ≠ 0) ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      dotQ d a q₁ * dotQ d b q₂ ≠ dotQ d b q₁ * dotQ d a q₂

/-- Rational crossing parameter `t ∈ ℚ` where `dotQ d a ((1 - t) q₁ + t q₂) = 0`. -/
def crossTime {I : Type*} [Fintype I] (d : I → ℤ) (q₁ q₂ : I → ℚ) (a : I → ℕ) : ℚ :=
  dotQ d a q₁ / (dotQ d a q₁ - dotQ d a q₂)

/-- Definitional formula for `crossTime`. -/
theorem crossTime_def {I : Type*} [Fintype I] (d : I → ℤ) (q₁ q₂ : I → ℚ) (a : I → ℕ) :
    crossTime d q₁ q₂ a = dotQ d a q₁ / (dotQ d a q₁ - dotQ d a q₂) := rfl

/-- Affine-linear evaluation of `dotQ d a` along the segment `(1 - t) • q₁ + t • q₂`. -/
theorem dotQ_seg_eq {I : Type*} [Fintype I] (d : I → ℤ) (q₁ q₂ : I → ℚ) (a : I → ℕ) (t : ℚ) :
    dotQ d a ((1 - t) • q₁ + t • q₂) = dotQ d a q₁ - t * (dotQ d a q₁ - dotQ d a q₂) := by
  rw [dotQ_add_right, dotQ_smul_right, dotQ_smul_right]; ring

/-- For off-wall endpoints, `crossTime d q₁ q₂ a ∈ (0, 1)` iff `q₁` and `q₂` lie on opposite
sides of `a^⊥`. -/
theorem crossTime_pos_and_lt_one_iff {I : Type*} [Fintype I] {d : I → ℤ} {q₁ q₂ : I → ℚ}
    {a : I → ℕ} (h1 : dotQ d a q₁ ≠ 0) (h2 : dotQ d a q₂ ≠ 0) :
    (0 < crossTime d q₁ q₂ a ∧ crossTime d q₁ q₂ a < 1) ↔
      (decide (0 < dotQ d a q₁) ≠ decide (0 < dotQ d a q₂)) := by
  unfold crossTime
  rcases lt_or_gt_of_ne h1 with h1n | h1p <;> rcases lt_or_gt_of_ne h2 with h2n | h2p
  · simp only [not_lt.mpr h1n.le, not_lt.mpr h2n.le, decide_false, ne_eq, not_true_eq_false,
      iff_false, not_and, not_lt]
    intro hpos
    by_cases hd : 0 < dotQ d a q₁ - dotQ d a q₂
    · have := div_neg_of_neg_of_pos h1n hd; linarith
    · have hdn : dotQ d a q₁ - dotQ d a q₂ < 0 := by
        by_contra h0
        have heq : dotQ d a q₁ - dotQ d a q₂ = 0 := by linarith
        rw [heq, div_zero] at hpos; exact lt_irrefl 0 hpos
      rw [le_div_iff_of_neg hdn]; linarith
  · simp only [not_lt.mpr h1n.le, h2p, decide_false, decide_true, ne_eq, Bool.false_eq_true,
      not_false_eq_true, iff_true]
    have hdn : dotQ d a q₁ - dotQ d a q₂ < 0 := by linarith
    refine ⟨div_pos_of_neg_of_neg h1n hdn, ?_⟩
    rw [div_lt_iff_of_neg hdn]; linarith
  · simp only [h1p, not_lt.mpr h2n.le, decide_true, decide_false, ne_eq, Bool.true_eq_false,
      not_false_eq_true, iff_true]
    have hdp : 0 < dotQ d a q₁ - dotQ d a q₂ := by linarith
    refine ⟨div_pos h1p hdp, ?_⟩
    rw [div_lt_iff₀ hdp]; linarith
  · simp only [h1p, h2p, decide_true, ne_eq, not_true_eq_false, iff_false, not_and, not_lt]
    intro hpos
    by_cases hd : 0 < dotQ d a q₁ - dotQ d a q₂
    · rw [le_div_iff₀ hd]; linarith
    · have hdn : dotQ d a q₁ - dotQ d a q₂ < 0 := by
        by_contra h0
        have heq : dotQ d a q₁ - dotQ d a q₂ = 0 := by linarith
        rw [heq, div_zero] at hpos; exact lt_irrefl 0 hpos
      have := div_neg_of_pos_of_neg h1p hdn; linarith

/-- Along a `SegGeneric` segment, `crossTime` is injective on crossed walls in `A`. -/
theorem crossTime_inj_of_segGeneric {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {q₁ q₂ : I → ℚ} (hgen : SegGeneric A d q₁ q₂) {a b : I → ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (ha_cross : 0 < crossTime d q₁ q₂ a ∧ crossTime d q₁ q₂ a < 1)
    (hb_cross : 0 < crossTime d q₁ q₂ b ∧ crossTime d q₁ q₂ b < 1)
    (heq : crossTime d q₁ q₂ a = crossTime d q₁ q₂ b) : a = b := by
  by_contra hne
  have hda : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := by
    intro h0; unfold crossTime at ha_cross; rw [h0, div_zero] at ha_cross
    exact lt_irrefl 0 ha_cross.1
  have hdb : dotQ d b q₁ - dotQ d b q₂ ≠ 0 := by
    intro h0; unfold crossTime at hb_cross; rw [h0, div_zero] at hb_cross
    exact lt_irrefl 0 hb_cross.1
  unfold crossTime at heq
  rw [div_eq_div_iff hda hdb] at heq
  apply hgen.2.2 a ha b hb hne
  linarith

/-- If `dotQ d a` does not vanish on the subsegment `[t₀, t₁]`, its strict sign is constant on the
endpoints `t₀` and `t₁`. -/
theorem dotQ_seg_sign_of_lt_crossTime {I : Type*} [Fintype I] {d : I → ℤ} {q₁ q₂ : I → ℚ}
    {a : I → ℕ} {t₀ t₁ : ℚ}
    (h0 : dotQ d a ((1 - t₀) • q₁ + t₀ • q₂) ≠ 0)
    (h1 : dotQ d a ((1 - t₁) • q₁ + t₁ • q₂) ≠ 0)
    (hno : ∀ t : ℚ, t₀ ≤ t → t ≤ t₁ → dotQ d a ((1 - t) • q₁ + t • q₂) ≠ 0)
    (hle : t₀ ≤ t₁) :
    decide (0 < dotQ d a ((1 - t₀) • q₁ + t₀ • q₂)) =
      decide (0 < dotQ d a ((1 - t₁) • q₁ + t₁ • q₂)) := by
  set y₀ := dotQ d a ((1 - t₀) • q₁ + t₀ • q₂)
  set y₁ := dotQ d a ((1 - t₁) • q₁ + t₁ • q₂)
  rcases lt_or_gt_of_ne h0 with h0n | h0p <;> rcases lt_or_gt_of_ne h1 with h1n | h1p
  · simp [not_lt.mpr h0n.le, not_lt.mpr h1n.le]
  · exfalso
    have hdiff : y₁ - y₀ ≠ 0 := by linarith
    set u := -y₀ / (y₁ - y₀)
    have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
    have hu1 : u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    set t := (1 - u) * t₀ + u * t₁
    have ht0 : t₀ ≤ t := by nlinarith
    have ht1 : t ≤ t₁ := by nlinarith
    apply hno t ht0 ht1
    have hlin : dotQ d a ((1 - t) • q₁ + t • q₂) = (1 - u) * y₀ + u * y₁ := by
      simp only [y₀, y₁, dotQ_seg_eq, t]; ring
    rw [hlin]
    simp only [u]; field_simp; ring
  · exfalso
    have hdiff : y₀ - y₁ ≠ 0 := by linarith
    set u := y₀ / (y₀ - y₁)
    have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
    have hu1 : u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    set t := (1 - u) * t₀ + u * t₁
    have ht0 : t₀ ≤ t := by nlinarith
    have ht1 : t ≤ t₁ := by nlinarith
    apply hno t ht0 ht1
    have hlin : dotQ d a ((1 - t) • q₁ + t • q₂) = (1 - u) * y₀ + u * y₁ := by
      simp only [y₀, y₁, dotQ_seg_eq, t]; ring
    rw [hlin]
    simp only [u]; field_simp; ring
  · simp [h0p, h1p]

private theorem walkSeg_nil_eq {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {q₁ q₂ : I → ℚ} {t₀ t₁ : ℚ} (hle : t₀ ≤ t₁)
    (ht₀ : ∀ a ∈ A, dotQ d a ((1 - t₀) • q₁ + t₀ • q₂) ≠ 0)
    (ht₁ : ∀ a ∈ A, dotQ d a ((1 - t₁) • q₁ + t₁ • q₂) ≠ 0)
    (hcov : ∀ a ∈ A, ∀ t : ℚ, t₀ < t → t < t₁ →
      dotQ d a ((1 - t) • q₁ + t • q₂) = 0 → a ∈ ([] : List (I → ℕ))) :
    chamberOfPoint A d ht₀ = chamberOfPoint A d ht₁ := by
  ext a ha
  rw [chamberOfPoint_sign ht₀ ha, chamberOfPoint_sign ht₁ ha]
  refine dotQ_seg_sign_of_lt_crossTime (ht₀ a ha) (ht₁ a ha) (fun t hle0 hle1 hzero ↦ ?_) hle
  have hlt0 : t₀ < t := lt_of_le_of_ne hle0 (fun h ↦ ht₀ a ha (by rwa [h]))
  have hlt1 : t < t₁ := lt_of_le_of_ne hle1 (fun h ↦ ht₁ a ha (by rwa [← h]))
  exact List.not_mem_nil (hcov a ha t hlt0 hlt1 hzero)

private theorem walkSeg_cons_step {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {q₁ q₂ : I → ℚ} {a₀ : I → ℕ} {rest : List (I → ℕ)} {t₀ t₁ : ℚ} (h0 : 0 ≤ t₀)
    (ht₀ : ∀ a ∈ A, dotQ d a ((1 - t₀) • q₁ + t₀ • q₂) ≠ 0)
    (ht₁ : ∀ a ∈ A, dotQ d a ((1 - t₁) • q₁ + t₁ • q₂) ≠ 0)
    (hws : ∀ a ∈ a₀ :: rest, a ∈ A ∧ t₀ < crossTime d q₁ q₂ a ∧ crossTime d q₁ q₂ a < t₁ ∧
      dotQ d a q₁ ≠ dotQ d a q₂)
    (hpw : (a₀ :: rest).Pairwise (fun a b ↦ crossTime d q₁ q₂ a < crossTime d q₁ q₂ b))
    (hcov : ∀ a ∈ A, ∀ t : ℚ, t₀ < t → t < t₁ →
      dotQ d a ((1 - t) • q₁ + t • q₂) = 0 → a ∈ a₀ :: rest) :
    let tmid := rest.head?.elim t₁ (fun b ↦ (crossTime d q₁ q₂ a₀ + crossTime d q₁ q₂ b) / 2)
    (∀ a ∈ A, dotQ d a ((1 - tmid) • q₁ + tmid • q₂) ≠ 0) ∧
    (0 ≤ tmid ∧ tmid ≤ t₁) ∧
    (∀ b ∈ rest, b ∈ A ∧ tmid < crossTime d q₁ q₂ b ∧ crossTime d q₁ q₂ b < t₁ ∧
      dotQ d b q₁ ≠ dotQ d b q₂) ∧
    (∀ a ∈ A, ∀ t : ℚ, tmid < t → t < t₁ → dotQ d a ((1 - t) • q₁ + t • q₂) = 0 → a ∈ rest) ∧
    (∀ h : ∀ a ∈ A, dotQ d a ((1 - tmid) • q₁ + tmid • q₂) ≠ 0,
      AdjacentSymm A d a₀ (chamberOfPoint A d ht₀) (chamberOfPoint A d h)) := by
  intro tmid
  set ta₀ := crossTime d q₁ q₂ a₀
  have ha₀_info := hws a₀ (List.mem_cons_self ..)
  have htmid_gt : ta₀ < tmid := by
    cases rest with
    | nil => exact ha₀_info.2.2.1
    | cons b _ =>
      have hlt : ta₀ < crossTime d q₁ q₂ b :=
        (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..)
      simp only [tmid, List.head?_cons, Option.elim_some]; linarith
  have htmid_le : tmid ≤ t₁ := by
    cases rest with
    | nil => exact le_rfl
    | cons b _ =>
      have hb := hws b (List.mem_cons_of_mem a₀ (List.mem_cons_self ..))
      simp only [tmid, List.head?_cons, Option.elim_some]; linarith [ha₀_info.2.2.1, hb.2.2.1]
  have htmid_lt_rest : ∀ b ∈ rest, tmid < crossTime d q₁ q₂ b := by
    cases rest with
    | nil => intro _ h; exact absurd h List.not_mem_nil
    | cons b bs =>
      intro c hc
      have hlt_ab : ta₀ < crossTime d q₁ q₂ b :=
        (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..)
      have hpw_rest := (List.pairwise_cons.mp hpw).2
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp only [tmid, List.head?_cons, Option.elim_some]; linarith
      · have hlt_bc := (List.pairwise_cons.mp hpw_rest).1 c hc'
        simp only [tmid, List.head?_cons, Option.elim_some]; linarith
  have htmid_ne : ∀ a ∈ A, dotQ d a ((1 - tmid) • q₁ + tmid • q₂) ≠ 0 := by
    cases rest with
    | nil => exact ht₁
    | cons b bs =>
      intro a ha hzero
      have ha_mem := hcov a ha tmid (lt_trans ha₀_info.2.1 htmid_gt)
        (by
          have hb := hws b (List.mem_cons_of_mem a₀ (List.mem_cons_self ..))
          simp only [tmid, List.head?_cons, Option.elim_some]
          linarith [ha₀_info.2.2.1, hb.2.2.1]) hzero
      have hdiff : dotQ d a q₁ ≠ dotQ d a q₂ := (hws a ha_mem).2.2.2
      have ht_eq : tmid = crossTime d q₁ q₂ a := by
        rw [dotQ_seg_eq] at hzero; unfold crossTime
        have hsub : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := sub_ne_zero.mpr hdiff
        field_simp; linarith
      rcases List.mem_cons.mp ha_mem with rfl | hrest
      · linarith
      · linarith [htmid_lt_rest a hrest]
  refine ⟨htmid_ne, ⟨le_trans h0 (le_of_lt (lt_trans ha₀_info.2.1 htmid_gt)), htmid_le⟩,
    fun b hb ↦ ?_, fun a ha t hltm hlt1 hzero ↦ ?_, fun htmid_ne' ↦ ?_⟩
  · have hi := hws b (List.mem_cons_of_mem a₀ hb)
    exact ⟨hi.1, htmid_lt_rest b hb, hi.2.2.1, hi.2.2.2⟩
  · have ha_mem := hcov a ha t (lt_trans (lt_trans ha₀_info.2.1 htmid_gt) hltm) hlt1 hzero
    rcases List.mem_cons.mp ha_mem with rfl | hrest
    · exfalso
      have hdiff : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := sub_ne_zero.mpr ha₀_info.2.2.2
      have hteq : t = ta₀ := by
        rw [dotQ_seg_eq] at hzero; simp only [ta₀, crossTime]; field_simp; linarith
      linarith
    · exact hrest
  · have ha₀_opp : decide (0 < dotQ d a₀ ((1 - t₀) • q₁ + t₀ • q₂)) ≠
        decide (0 < dotQ d a₀ ((1 - tmid) • q₁ + tmid • q₂)) := by
      have hdiff : dotQ d a₀ q₁ - dotQ d a₀ q₂ ≠ 0 := sub_ne_zero.mpr ha₀_info.2.2.2
      have h0eq : dotQ d a₀ ((1 - t₀) • q₁ + t₀ • q₂) =
          (ta₀ - t₀) * (dotQ d a₀ q₁ - dotQ d a₀ q₂) := by
        rw [dotQ_seg_eq]; simp only [ta₀, crossTime]; field_simp
      have hmeq : dotQ d a₀ ((1 - tmid) • q₁ + tmid • q₂) =
          (ta₀ - tmid) * (dotQ d a₀ q₁ - dotQ d a₀ q₂) := by
        rw [dotQ_seg_eq]; simp only [ta₀, crossTime]; field_simp
      rw [h0eq, hmeq]
      have hpos1 : 0 < ta₀ - t₀ := by linarith [ha₀_info.2.1]
      have hneg2 : ta₀ - tmid < 0 := by linarith [htmid_gt]
      rcases lt_or_gt_of_ne hdiff with hdneg | hdpos
      · have h1 := mul_neg_of_pos_of_neg hpos1 hdneg
        have h2 := mul_pos_of_neg_of_neg hneg2 hdneg
        simp [not_lt.mpr h1.le, h2]
      · have h1 := mul_pos hpos1 hdpos
        have h2 := mul_neg_of_neg_of_pos hneg2 hdpos
        simp [h1, not_lt.mpr h2.le]
    have hsame : ∀ a ∈ A, a ≠ a₀ →
        (chamberOfPoint A d ht₀).sign a = (chamberOfPoint A d htmid_ne').sign a := by
      intro a ha hne_a
      rw [chamberOfPoint_sign ht₀ ha, chamberOfPoint_sign htmid_ne' ha]
      refine dotQ_seg_sign_of_lt_crossTime (ht₀ a ha) (htmid_ne' a ha)
        (fun t hlt0 hltm hzero ↦ ?_) (le_of_lt (lt_trans ha₀_info.2.1 htmid_gt))
      have hlt0' : t₀ < t := lt_of_le_of_ne hlt0 (fun h ↦ ht₀ a ha (by rwa [h]))
      have hltm' : t < tmid := lt_of_le_of_ne hltm (fun h ↦ htmid_ne' a ha (by rwa [← h]))
      have ha_mem := hcov a ha t hlt0' (lt_of_lt_of_le hltm' htmid_le) hzero
      have hrest : a ∈ rest := (List.mem_cons.mp ha_mem).resolve_left hne_a
      have hdiff : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := sub_ne_zero.mpr (hws a ha_mem).2.2.2
      have hteq : t = crossTime d q₁ q₂ a := by
        rw [dotQ_seg_eq] at hzero; unfold crossTime; field_simp; linarith
      linarith [htmid_lt_rest a hrest]
    cases hs1 : (chamberOfPoint A d ht₀).sign a₀
    · right
      have hs2 : (chamberOfPoint A d htmid_ne').sign a₀ = true := by
        rw [chamberOfPoint_sign ht₀ ha₀_info.1] at hs1
        rw [chamberOfPoint_sign htmid_ne' ha₀_info.1]
        cases hs' : decide (0 < dotQ d a₀ ((1 - tmid) • q₁ + tmid • q₂))
        · exfalso; exact ha₀_opp (by rw [hs1, hs'])
        · rfl
      exact ⟨ha₀_info.1, hs2, hs1, fun a ha hne_a ↦ (hsame a ha hne_a).symm⟩
    · left
      have hs2 : (chamberOfPoint A d htmid_ne').sign a₀ = false := by
        rw [chamberOfPoint_sign ht₀ ha₀_info.1] at hs1
        rw [chamberOfPoint_sign htmid_ne' ha₀_info.1]
        cases hs' : decide (0 < dotQ d a₀ ((1 - tmid) • q₁ + tmid • q₂))
        · rfl
        · exfalso; exact ha₀_opp (by rw [hs1, hs'])
      exact ⟨ha₀_info.1, hs1, hs2, hsame⟩

/-- Build a `ChamberPath` along the segment `t ↦ (1 - t) • q₁ + t • q₂` on `[t₀, t₁]` given the
exact sorted list `ws` of walls vanishing in `(t₀, t₁)`. -/
def walkSeg {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ) (C : Finset (I → ℚ))
    (q₁ q₂ : I → ℚ) (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂) :
    ∀ (ws : List (I → ℕ)) (t₀ t₁ : ℚ),
      0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ 1 →
      (ht₀ : ∀ a ∈ A, dotQ d a ((1 - t₀) • q₁ + t₀ • q₂) ≠ 0) →
      (ht₁ : ∀ a ∈ A, dotQ d a ((1 - t₁) • q₁ + t₁ • q₂) ≠ 0) →
      (∀ a ∈ ws, a ∈ A ∧ t₀ < crossTime d q₁ q₂ a ∧ crossTime d q₁ q₂ a < t₁ ∧
        dotQ d a q₁ ≠ dotQ d a q₂) →
      ws.Pairwise (fun a b ↦ crossTime d q₁ q₂ a < crossTime d q₁ q₂ b) →
      (∀ a ∈ A, ∀ t : ℚ, t₀ < t → t < t₁ →
        dotQ d a ((1 - t) • q₁ + t • q₂) = 0 → a ∈ ws) →
      ChamberPath A d C (chamberOfPoint A d ht₀) (chamberOfPoint A d ht₁) :=
  List.rec
    (fun t₀ t₁ h0 hle h1 ht₀ ht₁ _ _ hcov ↦
      have heq : chamberOfPoint A d ht₀ = chamberOfPoint A d ht₁ := by
        exact walkSeg_nil_eq hle ht₀ ht₁ hcov
      heq ▸ ChamberPath.nil (chamberOfPoint A d ht₀)
        ⟨(1 - t₀) • q₁ + t₀ • q₂, inChamber_chamberOfPoint ht₀,
          coneCond_convex hc₁ hc₂ h0 (le_trans hle h1)⟩)
    (fun a₀ rest ih t₀ t₁ h0 hle h1 ht₀ ht₁ hws hpw hcov ↦
      let tmid : ℚ :=
        rest.head?.elim t₁ (fun b ↦ (crossTime d q₁ q₂ a₀ + crossTime d q₁ q₂ b) / 2)
      have htmid_ne : ∀ a ∈ A, dotQ d a ((1 - tmid) • q₁ + tmid • q₂) ≠ 0 := by
        exact (walkSeg_cons_step h0 ht₀ ht₁ hws hpw hcov).1
      have hadj : AdjacentSymm A d a₀ (chamberOfPoint A d ht₀) (chamberOfPoint A d htmid_ne) := by
        exact (walkSeg_cons_step h0 ht₀ ht₁ hws hpw hcov).2.2.2.2 htmid_ne
      ChamberPath.cons
        ⟨(1 - t₀) • q₁ + t₀ • q₂, inChamber_chamberOfPoint ht₀,
          coneCond_convex hc₁ hc₂ h0 (le_trans hle h1)⟩
        hadj
        (ih tmid t₁
          (by exact (walkSeg_cons_step h0 ht₀ ht₁ hws hpw hcov).2.1.1)
          (by exact (walkSeg_cons_step h0 ht₀ ht₁ hws hpw hcov).2.1.2) h1
          htmid_ne ht₁
          (by exact (walkSeg_cons_step h0 ht₀ ht₁ hws hpw hcov).2.2.1)
          (List.pairwise_cons.mp hpw).2
          (by exact (walkSeg_cons_step h0 ht₀ ht₁ hws hpw hcov).2.2.2.1)))

/-- Transporting the right endpoint of a `ChamberPath` preserves `pathWalls`. -/
theorem pathWalls_eqRec_right {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {σ₁ σ₂ σ₂' : Chamber A d} (h : σ₂ = σ₂')
    (p : ChamberPath A d C σ₁ σ₂) :
    pathWalls (h ▸ p) = pathWalls p := by
  subst h; rfl

/-- Transporting both endpoints of a `ChamberPath` preserves `pathWalls`. -/
theorem pathWalls_eqRec_both {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {C : Finset (I → ℚ)} {σ₁ σ₁' σ₂ σ₂' : Chamber A d} (h₁ : σ₁ = σ₁') (h₂ : σ₂ = σ₂')
    (p : ChamberPath A d C σ₁ σ₂) :
    pathWalls (h₁ ▸ h₂ ▸ p) = pathWalls p := by
  subst h₁; subst h₂; rfl

/-- The crossed wall list of `walkSeg` equals the input sorted wall list `ws`. -/
theorem pathWalls_walkSeg {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) (q₁ q₂ : I → ℚ) (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂)
    (ws : List (I → ℕ)) (t₀ t₁ : ℚ) (h0 : 0 ≤ t₀) (hle : t₀ ≤ t₁) (h1 : t₁ ≤ 1)
    (ht₀ : ∀ a ∈ A, dotQ d a ((1 - t₀) • q₁ + t₀ • q₂) ≠ 0)
    (ht₁ : ∀ a ∈ A, dotQ d a ((1 - t₁) • q₁ + t₁ • q₂) ≠ 0)
    (hws : ∀ a ∈ ws, a ∈ A ∧ t₀ < crossTime d q₁ q₂ a ∧ crossTime d q₁ q₂ a < t₁ ∧
      dotQ d a q₁ ≠ dotQ d a q₂)
    (hpw : ws.Pairwise (fun a b ↦ crossTime d q₁ q₂ a < crossTime d q₁ q₂ b))
    (hcov : ∀ a ∈ A, ∀ t : ℚ, t₀ < t → t < t₁ →
      dotQ d a ((1 - t) • q₁ + t • q₂) = 0 → a ∈ ws) :
    pathWalls (walkSeg A d C q₁ q₂ hc₁ hc₂ ws t₀ t₁ h0 hle h1 ht₀ ht₁ hws hpw hcov) = ws := by
  induction ws generalizing t₀ with
  | nil =>
    simp only [walkSeg, pathWalls_eqRec_right, pathWalls]
  | cons a₀ rest ih =>
    exact congrArg (a₀ :: ·) (ih ..)

/-- Sorted list of walls in `A` crossed along the open segment `(q₁, q₂)`. -/
noncomputable def segWalls {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (q₁ q₂ : I → ℚ) : List (I → ℕ) :=
  let crossSet : Finset (I → ℕ) :=
    A.filter (fun a ↦ 0 < crossTime d q₁ q₂ a ∧ crossTime d q₁ q₂ a < 1)
  ((crossSet.image (crossTime d q₁ q₂)).sort (· ≤ ·)).filterMap
    (fun t ↦ (crossSet.filter (fun a ↦ crossTime d q₁ q₂ a = t)).toList.head?)

/-- Membership in `segWalls A d q₁ q₂` for a generic segment means `a ∈ A` and
`crossTime d q₁ q₂ a ∈ (0, 1)`. -/
theorem mem_segWalls_iff {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    {q₁ q₂ : I → ℚ} (hgen : SegGeneric A d q₁ q₂) (a : I → ℕ) :
    a ∈ segWalls A d q₁ q₂ ↔ a ∈ A ∧ 0 < crossTime d q₁ q₂ a ∧ crossTime d q₁ q₂ a < 1 := by
  set crossSet : Finset (I → ℕ) :=
    A.filter (fun b ↦ 0 < crossTime d q₁ q₂ b ∧ crossTime d q₁ q₂ b < 1)
  have hmem : a ∈ segWalls A d q₁ q₂ ↔ a ∈ crossSet := by
    simp only [segWalls, crossSet, List.mem_filterMap, Finset.mem_sort, Finset.mem_image]
    constructor
    · rintro ⟨t, _, hhead⟩
      have hm := List.mem_of_head? hhead
      rw [Finset.mem_toList, Finset.mem_filter] at hm
      exact hm.1
    · intro ha
      refine ⟨crossTime d q₁ q₂ a, ⟨a, ha, rfl⟩, ?_⟩
      set S := crossSet.filter (fun b ↦ crossTime d q₁ q₂ b = crossTime d q₁ q₂ a)
      have hS : S = {a} := by
        ext b
        simp only [S, Finset.mem_filter, Finset.mem_singleton, crossSet]
        constructor
        · rintro ⟨⟨hbA, hbc⟩, heq⟩
          have ha' := Finset.mem_filter.mp ha
          exact crossTime_inj_of_segGeneric hgen hbA ha'.1 hbc ha'.2 heq
        · rintro rfl
          exact ⟨Finset.mem_filter.mp ha, rfl⟩
      rw [hS]
      simp
  rw [hmem, Finset.mem_filter]

/-- `segWalls A d q₁ q₂` is strictly ordered by `crossTime d q₁ q₂`. -/
theorem pairwise_segWalls {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (q₁ q₂ : I → ℚ) :
    (segWalls A d q₁ q₂).Pairwise (fun a b ↦ crossTime d q₁ q₂ a < crossTime d q₁ q₂ b) := by
  set crossSet : Finset (I → ℕ) :=
    A.filter (fun b ↦ 0 < crossTime d q₁ q₂ b ∧ crossTime d q₁ q₂ b < 1)
  have hsort_pw := Finset.pairwise_sort (crossSet.image (crossTime d q₁ q₂)) (· ≤ ·)
  have hnodup : ((crossSet.image (crossTime d q₁ q₂)).sort (· ≤ ·)).Pairwise (· ≠ ·) :=
    Finset.sort_nodup (crossSet.image (crossTime d q₁ q₂)) (· ≤ ·)
  have hstrict : ((crossSet.image (crossTime d q₁ q₂)).sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hsort_pw hnodup ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hsort_pw i j hi hj hij) (hnodup i j hi hj hij)
  refine hstrict.filterMap _ fun t₁ t₂ hlt a₁ ha₁ a₂ ha₂ ↦ ?_
  have hm1 := Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? ha₁))
  have hm2 := Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? ha₂))
  rw [hm1.2, hm2.2]; exact hlt

/-- Build the canonical generic straight-line `ChamberPath` from `q₁` to `q₂`. -/
noncomputable def segPath {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) {q₁ q₂ : I → ℚ} (hgen : SegGeneric A d q₁ q₂)
    (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂) :
    ChamberPath A d C (chamberOfPoint A d hgen.1) (chamberOfPoint A d hgen.2.1) :=
  have h0eq : (1 - (0 : ℚ)) • q₁ + (0 : ℚ) • q₂ = q₁ := by simp
  have h1eq : (1 - (1 : ℚ)) • q₁ + (1 : ℚ) • q₂ = q₂ := by simp
  have ht₀ : ∀ a ∈ A, dotQ d a ((1 - (0 : ℚ)) • q₁ + (0 : ℚ) • q₂) ≠ 0 := by
    simpa [h0eq] using hgen.1
  have ht₁ : ∀ a ∈ A, dotQ d a ((1 - (1 : ℚ)) • q₁ + (1 : ℚ) • q₂) ≠ 0 := by
    simpa [h1eq] using hgen.2.1
  have hch0 : chamberOfPoint A d ht₀ = chamberOfPoint A d hgen.1 := by
    ext a ha; simp [ha]
  have hch1 : chamberOfPoint A d ht₁ = chamberOfPoint A d hgen.2.1 := by
    ext a ha; simp [ha]
  hch0 ▸ hch1 ▸ walkSeg A d C q₁ q₂ hc₁ hc₂ (segWalls A d q₁ q₂) 0 1 le_rfl zero_le_one le_rfl
    ht₀ ht₁
    (fun a ha ↦ by
      have ha' := (mem_segWalls_iff hgen a).mp ha
      have hdiff : dotQ d a q₁ ≠ dotQ d a q₂ := by
        intro heq
        have hc0 := ha'.2.1
        unfold crossTime at hc0
        rw [heq, sub_self, div_zero] at hc0
        exact lt_irrefl 0 hc0
      exact ⟨ha'.1, ha'.2.1, ha'.2.2, hdiff⟩)
    (pairwise_segWalls A d q₁ q₂)
    (fun a ha t ht0 ht1 hzero ↦ by
      rw [mem_segWalls_iff hgen]
      have hdiff : dotQ d a q₁ - dotQ d a q₂ ≠ 0 := by
        intro h0
        rw [dotQ_seg_eq, h0, mul_zero, sub_zero] at hzero
        exact hgen.1 a ha hzero
      have hteq : crossTime d q₁ q₂ a = t := by
        rw [dotQ_seg_eq] at hzero
        unfold crossTime; field_simp; linarith
      exact ⟨ha, by rw [hteq]; exact ht0, by rw [hteq]; exact ht1⟩)

/-- The crossed wall list of `segPath` equals `segWalls A d q₁ q₂`. -/
theorem pathWalls_segPath {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) {q₁ q₂ : I → ℚ} (hgen : SegGeneric A d q₁ q₂)
    (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂) :
    pathWalls (segPath A d C hgen hc₁ hc₂) = segWalls A d q₁ q₂ := by
  simp only [segPath, pathWalls_eqRec_both, pathWalls_walkSeg]

/-- A wall belongs to `pathWalls (segPath ...)` iff it lies in `A` and separates the endpoints. -/
theorem mem_pathWalls_segPath_iff {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) {q₁ q₂ : I → ℚ} (hgen : SegGeneric A d q₁ q₂)
    (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂) (a : I → ℕ) :
    a ∈ pathWalls (segPath A d C hgen hc₁ hc₂) ↔
      a ∈ A ∧ (chamberOfPoint A d hgen.1).sign a ≠ (chamberOfPoint A d hgen.2.1).sign a := by
  rw [pathWalls_segPath, mem_segWalls_iff hgen]
  constructor
  · rintro ⟨ha, hcr⟩
    refine ⟨ha, ?_⟩
    rw [chamberOfPoint_sign hgen.1 ha, chamberOfPoint_sign hgen.2.1 ha]
    exact (crossTime_pos_and_lt_one_iff (hgen.1 a ha) (hgen.2.1 a ha)).mp hcr
  · rintro ⟨ha, hne⟩
    rw [chamberOfPoint_sign hgen.1 ha, chamberOfPoint_sign hgen.2.1 ha] at hne
    exact ⟨ha, (crossTime_pos_and_lt_one_iff (hgen.1 a ha) (hgen.2.1 a ha)).mpr hne⟩

/-- The wall list crossed by `segPath` has no duplicates. -/
theorem nodup_pathWalls_segPath {I : Type*} [Fintype I] (A : Finset (I → ℕ)) (d : I → ℤ)
    (C : Finset (I → ℚ)) {q₁ q₂ : I → ℚ} (hgen : SegGeneric A d q₁ q₂)
    (hc₁ : ConeCond C d q₁) (hc₂ : ConeCond C d q₂) :
    (pathWalls (segPath A d C hgen hc₁ hc₂)).Nodup := by
  rw [pathWalls_segPath]
  exact (pairwise_segWalls A d q₁ q₂).imp (fun {a b} hlt (heq : a = b) ↦ lt_irrefl _ (heq ▸ hlt))

/-- Perturb a point `q₂` inside its chamber `σ₂` and cone `C` so that `[q, q₂']` is generic
simultaneously with respect to every reference point `q` in a finite set `Q`. -/
theorem exists_segGeneric_perturb_finset {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {C : Finset (I → ℚ)}
    (hd : ∀ i, 0 < d i) (hA : ∀ a ∈ A, IsPrimVec a)
    (Q : Finset (I → ℚ)) (hQ : ∀ q ∈ Q, ∀ a ∈ A, dotQ d a q ≠ 0)
    {σ₂ : Chamber A d} (hσ₂ : InCone A d C σ₂) :
    ∃ q₂ : I → ℚ, InChamber A d σ₂ q₂ ∧ ConeCond C d q₂ ∧
      ∀ q ∈ Q, SegGeneric A d q q₂ := by
  classical
  obtain ⟨x, hx_ch, hx_c⟩ := hσ₂
  let P_ch : Finset (I → ℚ) :=
    A.image (fun a ↦ if σ₂.sign a then toRatVec a else -toRatVec a)
  let P : Finset (I → ℚ) := C ∪ P_ch
  let pairs : Finset ((I → ℕ) × (I → ℕ)) := (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2)
  let T : Finset (I → ℚ) :=
    (Q ×ˢ pairs).image (fun qp ↦
      (dotQ d qp.2.1 qp.1) • toRatVec qp.2.2 - (dotQ d qp.2.2 qp.1) • toRatVec qp.2.1)
  have hP : ∀ p ∈ P, 0 < weightedDotQ d p x := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpC | hpA
    · exact hx_c p hpC
    · rcases Finset.mem_image.mp hpA with ⟨a, ha, rfl⟩
      have hxa := hx_ch a ha
      cases hs : σ₂.sign a
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hxa ⊢
        rw [weightedDotQ_neg_left]; exact neg_pos.mpr hxa
      · simp only [hs, ↓reduceIte] at hxa ⊢
        exact hxa
  have hT : ∀ t ∈ T, t ≠ 0 := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨⟨q, a, b⟩, hmem, rfl⟩
    obtain ⟨hq, hp⟩ := Finset.mem_product.mp hmem
    obtain ⟨hab, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hqa := hQ q hq a ha
    rw [sub_eq_add_neg, ← neg_smul]
    exact primVec_linear_comb_ne_zero (hA b hb) (hA a ha) hne.symm (Or.inl hqa)
  obtain ⟨q₂, hq₂P, hq₂T⟩ := exists_small_perturb hd x P T hP hT
  have hq₂_ch : InChamber A d σ₂ q₂ := by
    intro a ha
    have hmem : (if σ₂.sign a then toRatVec a else -toRatVec a) ∈ P :=
      Finset.mem_union_right C (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    have hp := hq₂P _ hmem
    cases hs : σ₂.sign a
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      rw [weightedDotQ_neg_left] at hp
      exact neg_pos.mp hp
    · simp only [hs, ↓reduceIte] at hp ⊢
      exact hp
  have hq₂_c : ConeCond C d q₂ := fun c hc ↦ hq₂P c (Finset.mem_union_left P_ch hc)
  refine ⟨q₂, hq₂_ch, hq₂_c, fun q hq ↦ ⟨hQ q hq, fun a ha ↦ inChamber_ne_zero hq₂_ch ha,
    fun a ha b hb hne ↦ ?_⟩⟩
  have hmem : (dotQ d a q) • toRatVec b - (dotQ d b q) • toRatVec a ∈ T := by
    refine Finset.mem_image.mpr ⟨(q, a, b), Finset.mem_product.mpr ⟨hq,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩⟩, rfl⟩
  have hne0 := hq₂T _ hmem
  rw [sub_eq_add_neg, weightedDotQ_add_left, weightedDotQ_neg_left, weightedDotQ_smul_left,
    weightedDotQ_smul_left] at hne0
  intro heq
  apply hne0
  change dotQ d a q * dotQ d b q₂ + -(dotQ d b q * dotQ d a q₂) = 0
  linarith

/-- Cone connectedness: any two chambers in `InCone A d C` are connected by a `ChamberPath`
whose crossed walls are pairwise distinct and equal to `{a ∈ A | σ₁.sign a ≠ σ₂.sign a}`. -/
theorem exists_chamberPath_inCone {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {C : Finset (I → ℚ)}
    (hd : ∀ i, 0 < d i) (hA : ∀ a ∈ A, IsPrimVec a)
    {σ₁ σ₂ : Chamber A d} (h₁ : InCone A d C σ₁) (h₂ : InCone A d C σ₂) :
    ∃ p : ChamberPath A d C σ₁ σ₂,
      (pathWalls p).Nodup ∧ ∀ a, a ∈ pathWalls p ↔ a ∈ A ∧ σ₁.sign a ≠ σ₂.sign a := by
  obtain ⟨q₁, hq₁_ch, hq₁_c⟩ := h₁
  obtain ⟨q₂, hq₂_ch, hq₂_c, hgen⟩ := exists_segGeneric_perturb_finset hd hA {q₁}
    (fun q hq a ha ↦ by rw [Finset.mem_singleton.mp hq]; exact inChamber_ne_zero hq₁_ch ha) h₂
  have hg := hgen q₁ (Finset.mem_singleton_self q₁)
  have heq₁ : chamberOfPoint A d hg.1 = σ₁ := (eq_chamberOfPoint_of_inChamber hq₁_ch).symm
  have heq₂ : chamberOfPoint A d hg.2.1 = σ₂ := (eq_chamberOfPoint_of_inChamber hq₂_ch).symm
  set p := segPath A d C hg hq₁_c hq₂_c
  refine ⟨heq₁ ▸ heq₂ ▸ p, ?_, ?_⟩
  · have hnd := nodup_pathWalls_segPath A d C hg hq₁_c hq₂_c
    cases heq₁; cases heq₂; exact hnd
  · intro a
    have hm := mem_pathWalls_segPath_iff A d C hg hq₁_c hq₂_c a
    cases heq₁; cases heq₂; exact hm

/-- Non-vacuity witness: `Chamber A d` is nontrivial whenever `∀ i, 0 < d i` and `A` is a
nonempty arrangement of nonzero vectors (the all-positive and all-negative chambers differ). -/
theorem Chamber.nontrivial_of_nonempty {I : Type*} [Fintype I] {A : Finset (I → ℕ)} {d : I → ℤ}
    (hd : ∀ i, 0 < d i) (hA : ∀ a ∈ A, a ≠ 0) (hne : A.Nonempty) :
    Nontrivial (Chamber A d) := by
  obtain ⟨a₀, ha₀⟩ := hne
  have hneg_val : ∀ a ∈ A, dotQ d a (-(fun _ ↦ (1 : ℚ))) < 0 := fun a ha ↦ by
    have hpos : 0 < dotQ d a (fun _ ↦ (1 : ℚ)) := dotQ_ones_pos hd (hA a ha)
    have hneg_eq : dotQ d a (-(fun _ ↦ (1 : ℚ))) = -dotQ d a (fun _ ↦ (1 : ℚ)) :=
      weightedDotQ_neg_right d (toRatVec a) (fun _ ↦ 1)
    linarith
  have hneg : ∀ a ∈ A, dotQ d a (-(fun _ ↦ (1 : ℚ))) ≠ 0 := fun a ha ↦ (hneg_val a ha).ne
  refine ⟨⟨posChamber A d hd hA, chamberOfPoint A d hneg, fun h ↦ ?_⟩⟩
  have hs := congrArg (fun σ : Chamber A d ↦ σ.sign a₀) h
  rw [posChamber_sign hd hA ha₀, chamberOfPoint_sign hneg ha₀] at hs
  have hlt : ¬ (0 < dotQ d a₀ (-(fun _ ↦ (1 : ℚ)))) := not_lt.mpr (hneg_val a₀ ha₀).le
  simp [hlt] at hs

end HyperplaneChamberSection

end TauCeti
