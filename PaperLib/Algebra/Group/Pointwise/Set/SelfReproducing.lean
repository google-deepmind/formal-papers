module

public import PaperLib.GroupTheory.Semigroup.Monogenic
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Self-Reproducing Subsets in Semigroups and Coordinatewise Products

This module develops self-reproducing subsets (`Set.IsSelfReproducing`) and inclusion-minimal
self-reproducing subsets (`Set.IsMinSelfReproducing`) in multiplicative magmas, semigroups, and
commutative semigroups, together with coordinatewise-product uniform-tail and finite-support
dichotomies over normed division rings.

## Main declarations

- `Set.IsSelfReproducing`, `Set.isSelfReproducing_iff`, `Set.isSelfReproducing_singleton_iff`,
  `Set.IsSelfReproducing.image`, `Set.IsSelfReproducing.ppow_self`,
  `Set.IsSelfReproducing.image_ppow`, `Set.IsSelfReproducing.image_ppow_subset`:
  self-reproducing subsets $B \neq \emptyset$ satisfying $B \cdot B = B$, preservation under
  multiplicative maps, positive pointwise powers, and elementwise positive powers in commutative
  semigroups.
- `Set.IsMinSelfReproducing`, `Set.isMinSelfReproducing_iff`,
  `Set.isMinSelfReproducing_iff_minimal`, `Set.exists_isIdempotentElem_ppow_of_ppow_eq`,
  `Set.isMinSelfReproducing_iff_exists_isIdempotentElem`:
  minimal self-reproducing subsets and the classification theorem in commutative semigroups
  ($B$ is minimal self-reproducing if and only if $B = \{e\}$ for an idempotent $e$).
- `Set.coordNormSup`, `Set.coordNormSup_eq_zero_or_one_of_isSelfReproducing`,
  `Set.exists_finset_support_and_norm_le_one_of_isSelfReproducing`,
  `Set.coordNormSup_eq_zero_or_one_le_of_subset_mul_self`,
  `Set.exists_finset_support_of_subset_mul_self`:
  coordinatewise supremum norms, the $\{0, 1\}$ dichotomy and common finite support with unit
  coordinate norm bound for self-reproducing families with uniform tails, and the weaker
  factorization variant under $B \subseteq B \cdot B$.
- `Set.exists_nontrivial_isSelfReproducing_not_isMinSelfReproducing`,
  `Set.exists_nontrivial_not_isSelfReproducing`,
  `Set.exists_nontrivial_isMinSelfReproducing`:
  nontrivial positive and negative witnesses on $\mathbb{Z}$.
-/

@[expose] public section

namespace Set

open scoped Pointwise

/-! ### Self-Reproducing and Minimal Self-Reproducing Subsets -/

section Mul

variable {S : Type*} [Mul S]

/-- A subset $B \subseteq S$ of a multiplicative magma $S$ is *self-reproducing* if it is nonempty
and satisfies the pointwise product identity $B \cdot B = B$. -/
def IsSelfReproducing (B : Set S) : Prop :=
  B.Nonempty ∧ B * B = B

/-- Definitional unfolding of `Set.IsSelfReproducing`. -/
lemma isSelfReproducing_def (B : Set S) :
    IsSelfReproducing B = (B.Nonempty ∧ B * B = B) := rfl

/-- Characterization of `Set.IsSelfReproducing` by nonemptiness and $B \cdot B = B$. -/
@[grind =]
lemma isSelfReproducing_iff {B : Set S} :
    IsSelfReproducing B ↔ B.Nonempty ∧ B * B = B := Iff.rfl

/-- A self-reproducing subset is nonempty. -/
theorem IsSelfReproducing.nonempty {B : Set S} (hB : IsSelfReproducing B) : B.Nonempty := hB.1

/-- A self-reproducing subset satisfies $B \cdot B = B$. -/
theorem IsSelfReproducing.mul_self {B : Set S} (hB : IsSelfReproducing B) : B * B = B := hB.2

/-- A self-reproducing subset is closed under multiplication. -/
theorem IsSelfReproducing.mul_mem {B : Set S} (hB : IsSelfReproducing B) {x y : S}
    (hx : x ∈ B) (hy : y ∈ B) : x * y ∈ B :=
  hB.mul_self ▸ Set.mul_mem_mul hx hy

/-- Every element of a self-reproducing subset factors as a product of two elements of the
subset. -/
theorem IsSelfReproducing.exists_mul_eq {B : Set S} (hB : IsSelfReproducing B) {x : S}
    (hx : x ∈ B) : ∃ y ∈ B, ∃ z ∈ B, y * z = x := by
  have hx' : x ∈ B * B := hB.mul_self.symm ▸ hx
  exact Set.mem_mul.mp hx'

/-- A singleton $\{e\}$ is self-reproducing if and only if $e$ is an idempotent element. -/
@[simp, grind =]
theorem isSelfReproducing_singleton_iff {e : S} :
    IsSelfReproducing ({e} : Set S) ↔ IsIdempotentElem e := by
  rw [isSelfReproducing_iff, Set.singleton_mul_singleton, Set.singleton_eq_singleton_iff,
    isIdempotentElem_iff]
  exact and_iff_right (Set.singleton_nonempty e)

/-- The image of a self-reproducing subset under any map preserving multiplication is
self-reproducing. -/
theorem IsSelfReproducing.image {T : Type*} [Mul T] {B : Set S} (hB : IsSelfReproducing B)
    {f : S → T} (hf : ∀ x y, f (x * y) = f x * f y) : IsSelfReproducing (f '' B) := by
  refine ⟨hB.nonempty.image f, ?_⟩
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, hB.mul_mem hx hy, hf x y⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := hB.exists_mul_eq hz
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (hf x y).symm⟩

/-- A subset $B \subseteq S$ is *minimal self-reproducing* if it is self-reproducing and contains
no proper self-reproducing subset. -/
def IsMinSelfReproducing (B : Set S) : Prop :=
  IsSelfReproducing B ∧ ∀ C ⊆ B, IsSelfReproducing C → C = B

/-- Definitional unfolding of `Set.IsMinSelfReproducing`. -/
lemma isMinSelfReproducing_def (B : Set S) :
    IsMinSelfReproducing B = (IsSelfReproducing B ∧ ∀ C ⊆ B, IsSelfReproducing C → C = B) := rfl

@[simp, grind =]
lemma isMinSelfReproducing_iff {B : Set S} :
    IsMinSelfReproducing B ↔ IsSelfReproducing B ∧ ∀ C ⊆ B, IsSelfReproducing C → C = B := Iff.rfl

/-- `Set.IsMinSelfReproducing` agrees with `Minimal Set.IsSelfReproducing` under set inclusion. -/
theorem isMinSelfReproducing_iff_minimal {B : Set S} :
    IsMinSelfReproducing B ↔ Minimal IsSelfReproducing B := by
  rw [isMinSelfReproducing_iff, minimal_iff]
  constructor
  · rintro ⟨hB, hmin⟩
    exact ⟨hB, fun C hC hCB ↦ (hmin C hCB hC).symm⟩
  · rintro ⟨hB, hmin⟩
    exact ⟨hB, fun C hCB hC ↦ (hmin hC hCB).symm⟩

/-- Every singleton idempotent $\{e\}$ is minimal self-reproducing. -/
theorem isMinSelfReproducing_singleton_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) :
    IsMinSelfReproducing ({e} : Set S) := by
  refine ⟨isSelfReproducing_singleton_iff.mpr he, fun C hC hC_sr ↦ ?_⟩
  rcases Set.subset_singleton_iff_eq.mp hC with rfl | rfl
  · exact (Set.not_nonempty_empty hC_sr.nonempty).elim
  · rfl

end Mul

/-! ### Positive Powers and Minimal Self-Reproduction in Commutative Semigroups -/

section Semigroup

variable {S : Type*} [Semigroup S]

/-- For a self-reproducing subset $B$ of a semigroup $S$, every positive pointwise power
$B^n$ ($n \in \mathbb{N}_+$) equals $B$. -/
theorem IsSelfReproducing.ppow_self {B : Set S} (hB : IsSelfReproducing B) (n : ℕ+) :
    Semigroup.ppow B n = B := by
  induction n using PNat.recOn with
  | one => exact Semigroup.ppow_one B
  | succ k ih => rw [Semigroup.ppow_succ, ih, hB.mul_self]

/-- If two distinct positive powers of an element $u$ in a semigroup $S$ coincide, then some
positive power of $u$ is idempotent. -/
theorem exists_isIdempotentElem_ppow_of_ppow_eq {u : S} {r s : ℕ+} (hne : r ≠ s)
    (heq : Semigroup.ppow u r = Semigroup.ppow u s) :
    ∃ k : ℕ+, IsIdempotentElem (Semigroup.ppow u k) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_nat : (r : ℕ) < (s : ℕ) := hlt
    let d : ℕ+ := ⟨(s : ℕ) - (r : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
    have hrd : r + d = s := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
    exact ⟨r * d, Semigroup.isIdempotentElem_ppow_mul (hrd ▸ heq)⟩
  · have hgt_nat : (s : ℕ) < (r : ℕ) := hgt
    let d : ℕ+ := ⟨(r : ℕ) - (s : ℕ), Nat.sub_pos_of_lt hgt_nat⟩
    have hsd : s + d = r := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
    exact ⟨s * d, Semigroup.isIdempotentElem_ppow_mul (hsd ▸ heq.symm)⟩

end Semigroup

section CommSemigroup

variable {S : Type*} [CommSemigroup S]

private lemma ppow_mul_distrib (x y : S) (m : ℕ+) :
    Semigroup.ppow (x * y) m = Semigroup.ppow x m * Semigroup.ppow y m := by
  induction m using PNat.recOn with
  | one => simp only [Semigroup.ppow_one]
  | succ k ih =>
    rw [Semigroup.ppow_succ, ih, Semigroup.ppow_succ, Semigroup.ppow_succ]
    simp only [mul_assoc, mul_left_comm]

/-- In a commutative semigroup $S$, if $B$ is self-reproducing, then for every $m \in \mathbb{N}_+$
the elementwise $m$-th power image $\{b^m \mid b \in B\}$ is self-reproducing. -/
theorem IsSelfReproducing.image_ppow {B : Set S} (hB : IsSelfReproducing B) (m : ℕ+) :
    IsSelfReproducing ((fun x : S ↦ Semigroup.ppow x m) '' B) :=
  hB.image fun x y ↦ ppow_mul_distrib x y m

/-- In a semigroup $S$, if $B$ is self-reproducing, then every elementwise positive power
$b^m$ ($b \in B$, $m \in \mathbb{N}_+$) belongs to $B$. -/
theorem IsSelfReproducing.ppow_mem {T : Type*} [Semigroup T] {B : Set T}
    (hB : IsSelfReproducing B) {b : T} (hb : b ∈ B) (m : ℕ+) :
    Semigroup.ppow b m ∈ B := by
  induction m using PNat.recOn with
  | one => simpa only [Semigroup.ppow_one] using hb
  | succ k ih =>
    rw [Semigroup.ppow_succ]
    exact hB.mul_mem ih hb

/-- In a semigroup $S$, if $B$ is self-reproducing, then the elementwise $m$-th power image
$\{b^m \mid b \in B\}$ is contained in $B$ for every $m \in \mathbb{N}_+$. -/
theorem IsSelfReproducing.image_ppow_subset {T : Type*} [Semigroup T] {B : Set T}
    (hB : IsSelfReproducing B) (m : ℕ+) :
    (fun x : T ↦ Semigroup.ppow x m) '' B ⊆ B := by
  rintro _ ⟨b, hb, rfl⟩
  exact hB.ppow_mem hb m

private lemma two_pow_pnat_not_dvd_three (j : ℕ) : ¬ (3 ∣ 2 ^ j) := by
  intro hdvd
  have hcop : Nat.Coprime 3 (2 ^ j) := (by decide : Nat.Coprime 3 2).pow_right j
  have h1 : 3 ∣ 1 := by
    simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd (dvd_refl 3) hdvd
  omega

private def twoPowPNat (d : ℕ) : ℕ+ := ⟨2 ^ d, pow_pos (by decide) d⟩

private lemma twoPowPNat_zero : twoPowPNat 0 = 1 :=
  PNat.eq (pow_zero 2)

private lemma twoPowPNat_succ (d : ℕ) : twoPowPNat (d + 1) = 2 * twoPowPNat d :=
  PNat.eq (by
    change 2 ^ (d + 1) = 2 * 2 ^ d
    rw [pow_succ'])

/-- Classification of minimal self-reproducing subsets in a commutative semigroup: a subset
$B \subseteq S$ is minimal self-reproducing if and only if $B = \{e\}$ for an idempotent element
$e \in S$. -/
theorem isMinSelfReproducing_iff_exists_isIdempotentElem {B : Set S} :
    IsMinSelfReproducing B ↔ ∃ e : S, IsIdempotentElem e ∧ B = {e} := by
  constructor
  · intro hmin
    have hB : IsSelfReproducing B := hmin.1
    have hpow_eq : ∀ m : ℕ+, (fun x : S ↦ Semigroup.ppow x m) '' B = B := fun m ↦
      hmin.2 _ (hB.image_ppow_subset m) (hB.image_ppow m)
    -- Choose an initial element `b₀ ∈ B` and a sequence of successive square roots in `B`.
    obtain ⟨b₀, hb₀⟩ := hB.nonempty
    have hsqrt : ∀ x ∈ B, ∃ y ∈ B, y * y = x := fun x hx ↦ by
      have hx' : x ∈ (fun y : S ↦ Semigroup.ppow y 2) '' B := by rwa [hpow_eq 2]
      obtain ⟨y, hy, hyx⟩ := hx'
      refine ⟨y, hy, ?_⟩
      simpa only [show (2 : ℕ+) = 1 + 1 from rfl, Semigroup.ppow_succ, Semigroup.ppow_one] using hyx
    let next : {x : S // x ∈ B} → {x : S // x ∈ B} := fun x ↦
      ⟨Classical.choose (hsqrt x.val x.property), (Classical.choose_spec
          (hsqrt x.val x.property)).1⟩
    let bSub : ℕ → {x : S // x ∈ B} := fun j ↦ Nat.rec ⟨b₀, hb₀⟩ (fun _ cur ↦ next cur) j
    let b : ℕ → S := fun j ↦ (bSub j).val
    have hb_mem : ∀ j : ℕ, b j ∈ B := fun j ↦ (bSub j).property
    have hb_sq : ∀ j : ℕ, b (j + 1) * b (j + 1) = b j := fun j ↦
      (Classical.choose_spec (hsqrt (bSub j).val (bSub j).property)).2
    have hb_step : ∀ j : ℕ, ∀ q : ℕ+,
        Semigroup.ppow (b j) q = Semigroup.ppow (b (j + 1)) (2 * q) := by
      intro j q
      rw [Semigroup.ppow_mul]
      have h2 : Semigroup.ppow (b (j + 1)) 2 = b j := by
        rw [show (2 : ℕ+) = 1 + 1 from rfl, Semigroup.ppow_succ, Semigroup.ppow_one, hb_sq j]
      rw [h2]
    have hb_lift : ∀ j d : ℕ, ∀ q : ℕ+,
        Semigroup.ppow (b j) q = Semigroup.ppow (b (j + d)) (twoPowPNat d * q) := by
      intro j d
      induction d with
      | zero =>
        intro q
        rw [Nat.add_zero, twoPowPNat_zero, one_mul]
      | succ d ih =>
        intro q
        rw [ih q, hb_step (j + d), ← mul_assoc, ← twoPowPNat_succ, Nat.add_assoc]
    -- Consider the subset `D = {b_j ^ q | j ≥ 0, q ≥ 1}` of `B`.
    let D : Set S := {x : S | ∃ j : ℕ, ∃ q : ℕ+, x = Semigroup.ppow (b j) q}
    have hDB : D ⊆ B := by
      rintro x ⟨j, q, rfl⟩
      exact hB.ppow_mem (hb_mem j) q
    have hD_sr : IsSelfReproducing D := by
      refine ⟨⟨b 0, 0, 1, (Semigroup.ppow_one (b 0)).symm⟩, ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨_, ⟨j₁, q₁, rfl⟩, _, ⟨j₂, q₂, rfl⟩, rfl⟩ := Set.mem_mul.mp hx
        rcases le_total j₁ j₂ with hle | hle
        · let d := j₂ - j₁
          have hj₂ : j₁ + d = j₂ := Nat.add_sub_of_le hle
          rw [hb_lift j₁ d q₁, hj₂, ← Semigroup.ppow_add]
          exact ⟨j₂, twoPowPNat d * q₁ + q₂, rfl⟩
        · let d := j₁ - j₂
          have hj₁ : j₂ + d = j₁ := Nat.add_sub_of_le hle
          rw [hb_lift j₂ d q₂, hj₁, ← Semigroup.ppow_add]
          exact ⟨j₁, q₁ + twoPowPNat d * q₂, rfl⟩
      · rintro ⟨j, q, rfl⟩
        refine Set.mem_mul.mpr ⟨Semigroup.ppow (b (j + 1)) q, ⟨j + 1, q, rfl⟩,
          Semigroup.ppow (b (j + 1)) q, ⟨j + 1, q, rfl⟩, ?_⟩
        rw [← Semigroup.ppow_add, show q + q = 2 * q from PNat.eq (by
          simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]; omega), ← hb_step j q]
    have hDeqB : D = B := hmin.2 D hDB hD_sr
    -- Pick a cube root `c ∈ B` of `b₀` and compare `c ^ 3` with `b₀ = b_j ^ (2^j)`.
    have hb₀_cube : b₀ ∈ (fun x : S ↦ Semigroup.ppow x 3) '' B := by rwa [hpow_eq 3]
    obtain ⟨c, hcB, hc3⟩ := hb₀_cube
    have hcD : c ∈ D := hDeqB.symm ▸ hcB
    obtain ⟨j, q, rfl⟩ := hcD
    have hpow_eq_b0 :
        Semigroup.ppow (b j) (q * 3) = Semigroup.ppow (b j) (twoPowPNat j) := by
      calc
        Semigroup.ppow (b j) (q * 3)
            = Semigroup.ppow (Semigroup.ppow (b j) q) 3 := Semigroup.ppow_mul (b j) q 3
        _ = b₀ := hc3
        _ = Semigroup.ppow (b 0) 1 := (Semigroup.ppow_one (b 0)).symm
        _ = Semigroup.ppow (b (0 + j)) (twoPowPNat j * 1) := hb_lift 0 j 1
        _ = Semigroup.ppow (b j) (twoPowPNat j) := by
          rw [Nat.zero_add, mul_one]
    have hexp_ne : q * 3 ≠ twoPowPNat j := by
      intro heq
      have hval : ((q * 3 : ℕ+) : ℕ) = 2 ^ j := congrArg PNat.val heq
      have hdvd : 3 ∣ 2 ^ j := ⟨(q : ℕ), by
        rw [PNat.mul_coe, PNat.val_ofNat] at hval
        linarith⟩
      exact two_pow_pnat_not_dvd_three j hdvd
    obtain ⟨k, hk⟩ := exists_isIdempotentElem_ppow_of_ppow_eq hexp_ne hpow_eq_b0
    let e : S := Semigroup.ppow (b j) k
    have heB : e ∈ B := hB.ppow_mem (hb_mem j) k
    have hBeq : {e} = B :=
      hmin.2 {e} (Set.singleton_subset_iff.mpr heB) (isSelfReproducing_singleton_iff.mpr hk)
    exact ⟨e, hk, hBeq.symm⟩
  · rintro ⟨e, he, rfl⟩
    exact isMinSelfReproducing_singleton_of_isIdempotentElem he

end CommSemigroup

/-! ### Uniform Tails and Finite Support for Coordinatewise Products -/

section CoordinatewiseProducts

variable {ι 𝕜 : Type*} [NormedDivisionRing 𝕜]

/-- The coordinatewise supremum norm $\alpha_i(B) = \sup_{x \in B} \|x_i\|$ of a family
$B \subseteq \mathbb{k}^\iota$ at coordinate $i \in \iota$. -/
noncomputable def coordNormSup (B : Set (ι → 𝕜)) (i : ι) : ℝ :=
  sSup ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B)

/-- Definitional unfolding of `Set.coordNormSup`. -/
lemma coordNormSup_def (B : Set (ι → 𝕜)) (i : ι) :
    coordNormSup B i = sSup ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B) := rfl

/-- The coordinatewise supremum norm `Set.coordNormSup` is always nonnegative. -/
theorem coordNormSup_nonneg (B : Set (ι → 𝕜)) (i : ι) : 0 ≤ coordNormSup B i :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg (x i))

/-- Every element of $B$ has coordinate norm bounded by `Set.coordNormSup` whenever the
$i$-th coordinate norms are bounded above. -/
theorem norm_le_coordNormSup {B : Set (ι → 𝕜)} {i : ι}
    (hbdd : BddAbove ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B)) {x : ι → 𝕜} (hx : x ∈ B) :
    ‖x i‖ ≤ coordNormSup B i :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- If `Set.coordNormSup B i = 0` and the $i$-th coordinate norms are bounded above, then every
element of $B$ vanishes at coordinate $i$. -/
theorem apply_eq_zero_of_coordNormSup_eq_zero {B : Set (ι → 𝕜)} {i : ι}
    (hbdd : BddAbove ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B)) (h0 : coordNormSup B i = 0)
    {x : ι → 𝕜} (hx : x ∈ B) : x i = 0 := by
  have hle : ‖x i‖ ≤ 0 := h0 ▸ norm_le_coordNormSup hbdd hx
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg (x i)))

private lemma coordNormSup_mul_self_le {B : Set (ι → 𝕜)} {i : ι}
    (hBne : B.Nonempty) (hbdd : BddAbove ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B))
    (hsub : B ⊆ B * B) :
    coordNormSup B i ≤ coordNormSup B i * coordNormSup B i := by
  refine csSup_le (hBne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp (hsub hz)
  have hxle : ‖x i‖ ≤ coordNormSup B i := norm_le_coordNormSup hbdd hx
  have hyle : ‖y i‖ ≤ coordNormSup B i := norm_le_coordNormSup hbdd hy
  change ‖x i * y i‖ ≤ coordNormSup B i * coordNormSup B i
  rw [norm_mul]
  exact mul_le_mul hxle hyle (norm_nonneg (y i)) (coordNormSup_nonneg B i)

private lemma coordNormSup_sq_le_of_mul_self_subset {B : Set (ι → 𝕜)} {i : ι}
    (hBne : B.Nonempty) (hbdd : BddAbove ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B))
    (hsup : B * B ⊆ B) :
    coordNormSup B i * coordNormSup B i ≤ coordNormSup B i := by
  have hα_nonneg : 0 ≤ coordNormSup B i := coordNormSup_nonneg B i
  rcases hα_nonneg.eq_or_lt with hα0 | hα_pos
  · rw [← hα0, mul_zero]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    -- For any `0 < δ ≤ coordNormSup B i`, pick `x ∈ B` with `coordNormSup B i - δ < ‖x i‖`.
    have hstep : ∀ x ∈ B, ‖x i‖ * coordNormSup B i ≤ coordNormSup B i := by
      intro x hx
      by_cases hx0 : ‖x i‖ = 0
      · rw [hx0, zero_mul]; exact hα_nonneg
      · have hxpos : 0 < ‖x i‖ := lt_of_le_of_ne (norm_nonneg (x i)) (Ne.symm hx0)
        have hle_div : coordNormSup B i ≤ coordNormSup B i / ‖x i‖ := by
          refine csSup_le (hBne.image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          rw [le_div_iff₀ hxpos, mul_comm]
          have hxy : x * y ∈ B := hsup (Set.mul_mem_mul hx hy)
          have hbound : ‖(x * y) i‖ ≤ coordNormSup B i := norm_le_coordNormSup hbdd hxy
          simpa only [Pi.mul_apply, norm_mul] using hbound
        exact (le_div_iff₀ hxpos).mp hle_div |> fun h ↦ by rwa [mul_comm] at h
    have hle_div' : coordNormSup B i ≤ 1 := by
      refine csSup_le (hBne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hmul := hstep x hx
      nlinarith
    have : coordNormSup B i * coordNormSup B i ≤ coordNormSup B i := by nlinarith
    linarith

/-- For a nonempty coordinatewise family $B \subseteq \mathbb{k}^\iota$ satisfying
$B \subseteq B \cdot B$ with bounded coordinates, every coordinate supremum norm satisfies
$\alpha_i = 0$ or $\alpha_i \ge 1$. -/
theorem coordNormSup_eq_zero_or_one_le_of_subset_mul_self {B : Set (ι → 𝕜)}
    (hBne : B.Nonempty) (hsub : B ⊆ B * B)
    (hbdd : ∀ i, BddAbove ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B)) (i : ι) :
    coordNormSup B i = 0 ∨ 1 ≤ coordNormSup B i := by
  have hnonneg : 0 ≤ coordNormSup B i := coordNormSup_nonneg B i
  have hle : coordNormSup B i ≤ coordNormSup B i * coordNormSup B i :=
    coordNormSup_mul_self_le hBne (hbdd i) hsub
  rcases hnonneg.eq_or_lt with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr (by nlinarith)

/-- Under the weaker factorization hypothesis $B \subseteq B \cdot B$ and uniform tails, only
finitely many coordinates have nonzero supremum norm. -/
theorem finite_coordNormSup_ne_zero_of_subset_mul_self {B : Set (ι → 𝕜)}
    (hBne : B.Nonempty) (hsub : B ⊆ B * B)
    (hbdd : ∀ i, BddAbove ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B))
    (htail : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ coordNormSup B i}.Finite) :
    {i : ι | coordNormSup B i ≠ 0}.Finite := by
  refine (htail 1 one_pos).subset fun i hi ↦ ?_
  rcases coordNormSup_eq_zero_or_one_le_of_subset_mul_self hBne hsub hbdd i with h0 | h1
  · exact (hi h0).elim
  · exact h1

/-- Under the weaker factorization hypothesis $B \subseteq B \cdot B$ and uniform tails, all
elements of $B$ are supported on a single common finite set of coordinates. -/
theorem exists_finset_support_of_subset_mul_self {B : Set (ι → 𝕜)}
    (hBne : B.Nonempty) (hsub : B ⊆ B * B)
    (hbdd : ∀ i, BddAbove ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B))
    (htail : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ coordNormSup B i}.Finite) :
    ∃ E : Finset ι, ∀ x ∈ B, ∀ i ∉ E, x i = 0 := by
  have hfin : {i : ι | coordNormSup B i ≠ 0}.Finite :=
    finite_coordNormSup_ne_zero_of_subset_mul_self hBne hsub hbdd htail
  refine ⟨hfin.toFinset, fun x hx i hi ↦ ?_⟩
  have h0 : coordNormSup B i = 0 := by
    by_contra hne
    exact hi (hfin.mem_toFinset.mpr hne)
  exact apply_eq_zero_of_coordNormSup_eq_zero (hbdd i) h0 hx

/-- For a self-reproducing coordinatewise family $B \subseteq \mathbb{k}^\iota$ with bounded
coordinates, every coordinate supremum norm equals $0$ or $1$. -/
theorem coordNormSup_eq_zero_or_one_of_isSelfReproducing {B : Set (ι → 𝕜)}
    (hB : IsSelfReproducing B) (hbdd : ∀ i, BddAbove ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B)) (i : ι) :
    coordNormSup B i = 0 ∨ coordNormSup B i = 1 := by
  have hle : coordNormSup B i ≤ coordNormSup B i * coordNormSup B i :=
    coordNormSup_mul_self_le hB.nonempty (hbdd i) hB.mul_self.symm.subset
  have hge : coordNormSup B i * coordNormSup B i ≤ coordNormSup B i :=
    coordNormSup_sq_le_of_mul_self_subset hB.nonempty (hbdd i) hB.mul_self.subset
  have hsq : coordNormSup B i * coordNormSup B i = coordNormSup B i := le_antisymm hge hle
  have hfac : coordNormSup B i * (coordNormSup B i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- For any coordinatewise family $B \subseteq \mathbb{k}^\iota$ with uniform tails, the set
$\{i \in \iota \mid \alpha_i(B) = 1\}$ is finite. -/
theorem finite_coordNormSup_eq_one {B : Set (ι → 𝕜)}
    (htail : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ coordNormSup B i}.Finite) :
    {i : ι | coordNormSup B i = 1}.Finite :=
  (htail (1 / 2) (by norm_num)).subset fun _ hi ↦ by
    have hi' : coordNormSup B _ = 1 := hi
    change (1 / 2 : ℝ) ≤ coordNormSup B _
    linarith

/-- Uniform-tail finite support and unit norm bound for self-reproducing coordinatewise families:
there exists a finite set $E \subseteq \iota$ equal to $\{i \mid \alpha_i(B) = 1\}$ such that
every $x \in B$ vanishes outside $E$ and satisfies $\|x_i\| \le 1$ for all $i \in \iota$. -/
theorem exists_finset_support_and_norm_le_one_of_isSelfReproducing {B : Set (ι → 𝕜)}
    (hB : IsSelfReproducing B) (hbdd : ∀ i, BddAbove ((fun x : ι → 𝕜 ↦ ‖x i‖) '' B))
    (htail : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ coordNormSup B i}.Finite) :
    ∃ E : Finset ι, (E : Set ι) = {i : ι | coordNormSup B i = 1} ∧
      ∀ x ∈ B, (∀ i ∉ E, x i = 0) ∧ ∀ i : ι, ‖x i‖ ≤ 1 := by
  have hfin : {i : ι | coordNormSup B i = 1}.Finite := finite_coordNormSup_eq_one htail
  refine ⟨hfin.toFinset, hfin.coe_toFinset, fun x hx ↦ ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩⟩
  · have hne1 : coordNormSup B i ≠ 1 := fun h1 ↦ hi (hfin.mem_toFinset.mpr h1)
    rcases coordNormSup_eq_zero_or_one_of_isSelfReproducing hB hbdd i with h0 | h1
    · exact apply_eq_zero_of_coordNormSup_eq_zero (hbdd i) h0 hx
    · exact (hne1 h1).elim
  · have hle : ‖x i‖ ≤ coordNormSup B i := norm_le_coordNormSup (hbdd i) hx
    rcases coordNormSup_eq_zero_or_one_of_isSelfReproducing hB hbdd i with h0 | h1
    · linarith
    · linarith

end CoordinatewiseProducts

/-! ### Nontrivial Witnesses -/

section NonVacuityWitnesses

/-- Positive witness for `Set.IsSelfReproducing` and negative witness for
`Set.IsMinSelfReproducing`: in the nontrivial commutative semigroup $(\mathbb{Z}, \cdot)$, the
subset $\{0, 1\}$ is self-reproducing but not minimal self-reproducing. -/
theorem exists_nontrivial_isSelfReproducing_not_isMinSelfReproducing :
    ∃ (S : Type) (_ : Nontrivial S) (_ : CommSemigroup S) (B : Set S),
      IsSelfReproducing B ∧ ¬ IsMinSelfReproducing B := by
  refine ⟨ℤ, inferInstance, inferInstance, ({0, 1} : Set ℤ), ?_, ?_⟩
  · refine ⟨⟨0, by simp⟩, ?_⟩
    ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, mul_zero 0⟩
      · exact ⟨1, Or.inr rfl, 1, Or.inr rfl, mul_one 1⟩
  · intro hmin
    have hsub : ({1} : Set ℤ) ⊆ {0, 1} := by simp
    have h1 : IsSelfReproducing ({1} : Set ℤ) :=
      isSelfReproducing_singleton_iff.mpr (by simp [IsIdempotentElem])
    have heq : ({1} : Set ℤ) = {0, 1} := hmin.2 {1} hsub h1
    have h0 : (0 : ℤ) ∈ ({1} : Set ℤ) := by rw [heq]; simp
    simp at h0

/-- Negative witness for `Set.IsSelfReproducing`: in $(\mathbb{Z}, \cdot)$, the singleton $\{2\}$
is not self-reproducing. -/
theorem exists_nontrivial_not_isSelfReproducing :
    ∃ (S : Type) (_ : Nontrivial S) (_ : CommSemigroup S) (B : Set S),
      ¬ IsSelfReproducing B := by
  refine ⟨ℤ, inferInstance, inferInstance, ({2} : Set ℤ), ?_⟩
  rw [isSelfReproducing_singleton_iff, isIdempotentElem_iff]
  decide

/-- Positive witness for `Set.IsMinSelfReproducing`: in $(\mathbb{Z}, \cdot)$, the singleton
$\{1\}$ is minimal self-reproducing. -/
theorem exists_nontrivial_isMinSelfReproducing :
    ∃ (S : Type) (_ : Nontrivial S) (_ : CommSemigroup S) (B : Set S),
      IsMinSelfReproducing B :=
  ⟨ℤ, inferInstance, inferInstance, ({1} : Set ℤ),
    isMinSelfReproducing_singleton_of_isIdempotentElem (by simp [IsIdempotentElem])⟩

end NonVacuityWitnesses

end Set
