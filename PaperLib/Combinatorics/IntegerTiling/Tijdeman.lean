module

public import PaperLib.Combinatorics.IntegerTiling.BoxProduct
public import PaperLib.Combinatorics.IntegerTiling.SubgroupReduction

/-!
# Periodic Integer Tilings: Periodic Lifts, Sands's Theorem, and Two-Prime Coven–Meyerowitz

This module bridges cyclic tilings $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with $M$-periodic
translational tilings of $\mathbb{Z}$, proves Sands's two-prime subgroup theorem for periods with
at most two distinct prime divisors, and establishes the full Coven–Meyerowitz condition `(T2)` for
periods with at most two prime factors, tiles whose cardinality has at most two prime factors, and
cyclic tilings $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ where $\gcd(|A|, |B|)$ has at most two prime
factors (including almost-squarefree and squarefree periods).

## Main declarations

* `ZMod.liftToInt`, `ZMod.periodicComplement`,
  `ZMod.isComplement_liftToInt_periodicComplement_iff`,
  `ZMod.IsTiling.isComplement_liftToInt_periodicComplement`,
  `ZMod.exists_isTiling_of_isComplement_periodic`: canonical lift of $A \subseteq
  \mathbb{Z}/M\mathbb{Z}$ to $\{0, \dots, M - 1\} \subset \mathbb{Z}$, $M$-periodic integer
  complement $T = \{\mathrm{val}(b) + M k : b \in B,\, k \in \mathbb{Z}\}$, and equivalence between
  `AddSubgroup.IsComplement` on $\mathbb{Z}$ and `ZMod.IsTiling`.
* `ZMod.IsTiling.exists_prime_subset_grid_of_card_primeFactors_le_two`,
  `ZMod.sands_subgroup_of_prime_pow`, `ZMod.sands_subgroup_of_two_primes`: Sands's two-prime
  subgroup theorem in `primeFactors`, prime-power, and two-prime-power forms.
* `ZMod.satisfiesT2_univ`,
  `ZMod.IsTiling.satisfiesT2_of_card_primeFactors_period_le_two`,
  `ZMod.IsTiling.satisfiesT2_of_card_primeFactors_le_two`,
  `ZMod.IsTiling.satisfiesT2_right_of_card_primeFactors_le_two`: the Coven–Meyerowitz `(T2)`
  theorem for periods with at most two prime factors and for tiles of arbitrary period whose
  cardinality has at most two prime factors.
* `ZMod.IsTiling.satisfiesT2_of_card_primeFactors_gcd_le_two`,
  `ZMod.IsTiling.satisfiesT2_of_almost_squarefree`, `ZMod.IsTiling.satisfiesT2_of_squarefree`:
  the two-common-prime tiling theorem ($\omega(\gcd(|A|, |B|)) \le 2$) and its specializations to
  periods squarefree outside at most two primes and squarefree periods.
* `ZMod.isTiling_grid_zero_image_range`,
  `ZMod.exists_isComplement_liftToInt_periodicComplement_int`,
  `ZMod.exists_not_isComplement_liftToInt_periodicComplement_int`,
  `ZMod.exists_sands_subgroup_unique_branch_zmod_twelve`,
  `ZMod.exists_not_subset_grid_of_zero_notMem_zmod_six`,
  `ZMod.exists_isTiling_three_prime_factors_satisfiesT2`: canonical grid–interval cyclic tilings
  and concrete `[Nontrivial]` positive, negative, and sharpness witnesses.
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace ZMod

/-! ### Periodic Integer Tilings of $\mathbb{Z}$ and Cyclic Reduction -/

section PeriodicIntegerTiling

variable {M : ℕ}

/-- The canonical lift $\widetilde{A} = \{\mathrm{val}(a) : a \in A\} \subset \mathbb{Z}$ of a
finite subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ to least nonnegative integer representatives. -/
def liftToInt (A : Finset (ZMod M)) : Finset ℤ := A.image fun a ↦ (a.val : ℤ)

theorem liftToInt_def (A : Finset (ZMod M)) : liftToInt A = A.image fun a ↦ (a.val : ℤ) := rfl

@[simp, grind =]
theorem mem_liftToInt_iff {A : Finset (ZMod M)} {z : ℤ} :
    z ∈ liftToInt A ↔ ∃ a ∈ A, (a.val : ℤ) = z := Finset.mem_image

@[simp, grind =]
theorem liftToInt_empty : liftToInt (∅ : Finset (ZMod M)) = ∅ := by simp [liftToInt_def]

@[simp, grind =]
theorem liftToInt_singleton (a : ZMod M) :
    liftToInt ({a} : Finset (ZMod M)) = {(a.val : ℤ)} := by simp [liftToInt_def]

/-- Every canonical integer lift in `liftToInt A` is nonnegative. -/
theorem liftToInt_nonneg {A : Finset (ZMod M)} {z : ℤ} (hz : z ∈ liftToInt A) : 0 ≤ z := by
  rcases mem_liftToInt_iff.mp hz with ⟨a, _, rfl⟩; exact Nat.cast_nonneg a.val

/-- For $M \ne 0$, every canonical integer lift in `liftToInt A` is strictly less than $M$. -/
theorem liftToInt_lt [NeZero M] {A : Finset (ZMod M)} {z : ℤ} (hz : z ∈ liftToInt A) :
    z < (M : ℤ) := by
  rcases mem_liftToInt_iff.mp hz with ⟨a, _, rfl⟩; exact_mod_cast val_lt a

private lemma injOn_intCast_val [NeZero M] : Function.Injective fun a : ZMod M ↦ (a.val : ℤ) :=
  fun _ _ h ↦ val_injective M (Int.ofNat.inj h)

@[simp, grind =]
theorem card_liftToInt [NeZero M] (A : Finset (ZMod M)) : (liftToInt A).card = A.card :=
  Finset.card_image_of_injective A injOn_intCast_val

/-- Reducing any element of `liftToInt A` modulo $M$ ($M \ne 0$) lands back in $A$. -/
theorem intCast_mem_of_mem_liftToInt [NeZero M] {A : Finset (ZMod M)} {z : ℤ}
    (hz : z ∈ liftToInt A) : (z : ZMod M) ∈ A := by
  rcases mem_liftToInt_iff.mp hz with ⟨a, ha, rfl⟩; simpa using ha

/-- The $M$-periodic integer translation set
$T = \{\mathrm{val}(b) + M k : b \in B,\, k \in \mathbb{Z}\} \subseteq \mathbb{Z}$ associated to a
subset $B \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def periodicComplement (M : ℕ) (B : Finset (ZMod M)) : Set ℤ :=
  {t : ℤ | ∃ b ∈ B, ∃ k : ℤ, t = (b.val : ℤ) + (M : ℤ) * k}

theorem periodicComplement_def (M : ℕ) (B : Finset (ZMod M)) :
    periodicComplement M B = {t : ℤ | ∃ b ∈ B, ∃ k : ℤ, t = (b.val : ℤ) + (M : ℤ) * k} := rfl

/-- Existential membership characterization of `periodicComplement M B`. -/
theorem mem_periodicComplement_iff_exists {B : Finset (ZMod M)} {t : ℤ} :
    t ∈ periodicComplement M B ↔ ∃ b ∈ B, ∃ k : ℤ, t = (b.val : ℤ) + (M : ℤ) * k := Iff.rfl

/-- For $M \ne 0$, an integer $t \in \mathbb{Z}$ lies in `periodicComplement M B` if and only if
its residue class `(t : ZMod M)` belongs to $B$. -/
@[simp, grind =]
theorem mem_periodicComplement_iff [NeZero M] {B : Finset (ZMod M)} {t : ℤ} :
    t ∈ periodicComplement M B ↔ (t : ZMod M) ∈ B := by
  rw [mem_periodicComplement_iff_exists]
  refine ⟨fun ⟨b, hb, k, htk⟩ ↦ ?_, fun ht ↦ ?_⟩
  · subst htk
    have hcast : (((b.val : ℤ) + (M : ℤ) * k : ℤ) : ZMod M) = b := by simp
    rwa [hcast]
  · set b : ZMod M := (t : ZMod M)
    have hzero : ((t - (b.val : ℤ) : ℤ) : ZMod M) = 0 := by simp [b]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (t - (b.val : ℤ)) M).mp hzero
    exact ⟨b, ht, k, eq_add_of_sub_eq' hk⟩

@[simp, grind =]
theorem periodicComplement_empty (M : ℕ) : periodicComplement M (∅ : Finset (ZMod M)) = ∅ := by
  ext t; simp [periodicComplement_def]

@[simp, grind =]
theorem periodicComplement_univ [NeZero M] :
    periodicComplement M (Finset.univ : Finset (ZMod M)) = Set.univ := by ext t; simp

/-- `periodicComplement M B` is invariant under shifting by any integer multiple of $M$. -/
theorem add_mul_period_mem_periodicComplement_iff (B : Finset (ZMod M)) (t k : ℤ) :
    t + (M : ℤ) * k ∈ periodicComplement M B ↔ t ∈ periodicComplement M B := by
  simp only [mem_periodicComplement_iff_exists]
  exact ⟨fun ⟨b, hb, m, hm⟩ ↦ ⟨b, hb, m - k, by linarith⟩,
    fun ⟨b, hb, m, hm⟩ ↦ ⟨b, hb, m + k, by linarith⟩⟩

theorem add_period_mem_periodicComplement_iff (B : Finset (ZMod M)) (t : ℤ) :
    t + (M : ℤ) ∈ periodicComplement M B ↔ t ∈ periodicComplement M B := by
  simpa using add_mul_period_mem_periodicComplement_iff B t 1

/-- Pointwise $M$-periodicity $(M : \mathbb{Z}) +ᵥ \mathrm{periodicComplement}\,M\,B =
\mathrm{periodicComplement}\,M\,B$. -/
theorem vadd_period_periodicComplement (B : Finset (ZMod M)) :
    (M : ℤ) +ᵥ periodicComplement M B = periodicComplement M B := by
  ext t
  simp only [Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ add_comm (M : ℤ) s ▸
    (add_period_mem_periodicComplement_iff B s).mpr hs,
    fun ht ↦ ⟨t - (M : ℤ), ?_, by ring⟩⟩
  rw [show t - (M : ℤ) = t + (M : ℤ) * (-1) by ring]
  exact (add_mul_period_mem_periodicComplement_iff B t (-1)).mpr ht

/-- Exact bridge between cyclic tilings of $\mathbb{Z}/M\mathbb{Z}$ and $M$-periodic translational
tilings of $\mathbb{Z}$: for $M \ne 0$ and $A, B \subseteq \mathbb{Z}/M\mathbb{Z}$,
$\widetilde{A} \oplus \mathrm{periodicComplement}(M, B) = \mathbb{Z}$ if and only if
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$. -/
theorem isComplement_liftToInt_periodicComplement_iff [NeZero M] {A B : Finset (ZMod M)} :
    AddSubgroup.IsComplement ((liftToInt A : Finset ℤ) : Set ℤ) (periodicComplement M B) ↔
      IsTiling A B := by
  rw [AddSubgroup.isComplement_iff_existsUnique, isTiling_iff_existsUnique]
  refine ⟨fun hcomp z ↦ ?_, fun htil n ↦ ?_⟩
  · obtain ⟨⟨⟨u, hu⟩, ⟨t, ht⟩⟩, hsum, huniq⟩ := hcomp (z.val : ℤ)
    rw [Finset.mem_coe, mem_liftToInt_iff] at hu
    rcases hu with ⟨a, ha, rfl⟩
    have hb : (t : ZMod M) ∈ B := mem_periodicComplement_iff.mp ht
    have hsum_mod : a + (t : ZMod M) = z := by
      have hc := congrArg (Int.cast : ℤ → ZMod M) hsum
      simpa using hc
    refine ⟨(a, (t : ZMod M)), ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hsum_mod⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨hab', hsum'⟩
    rcases Finset.mem_product.mp hab' with ⟨ha', hb'⟩
    have hu' : (a'.val : ℤ) ∈ ((liftToInt A : Finset ℤ) : Set ℤ) :=
      Finset.mem_coe.mpr (mem_liftToInt_iff.mpr ⟨a', ha', rfl⟩)
    set t' : ℤ := (z.val : ℤ) - (a'.val : ℤ)
    have ht'_cast : (t' : ZMod M) = b' := by
      dsimp only at hsum'
      dsimp only [t']
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, natCast_zmod_val, natCast_zmod_val,
        ← hsum', add_sub_cancel_left]
    have ht' : t' ∈ periodicComplement M B :=
      mem_periodicComplement_iff.mpr (ht'_cast ▸ hb')
    have heq := huniq (⟨(a'.val : ℤ), hu'⟩, ⟨t', ht'⟩) (add_sub_cancel (a'.val : ℤ) (z.val : ℤ))
    have ha_eq : a' = a := injOn_intCast_val (congrArg Subtype.val (Prod.ext_iff.mp heq).1)
    have ht_eq : t' = t := congrArg Subtype.val (Prod.ext_iff.mp heq).2
    exact Prod.ext ha_eq (by rw [← ht'_cast, ht_eq])
  · obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, huniq⟩ := htil (n : ZMod M)
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have hu : (a.val : ℤ) ∈ ((liftToInt A : Finset ℤ) : Set ℤ) :=
      Finset.mem_coe.mpr (mem_liftToInt_iff.mpr ⟨a, ha, rfl⟩)
    set t : ℤ := n - (a.val : ℤ)
    have ht : t ∈ periodicComplement M B := by
      rw [mem_periodicComplement_iff]
      dsimp only [t]
      dsimp only at hsum
      rw [Int.cast_sub, Int.cast_natCast, natCast_zmod_val, ← hsum, add_sub_cancel_left]
      exact hb
    refine ⟨(⟨(a.val : ℤ), hu⟩, ⟨t, ht⟩), add_sub_cancel (a.val : ℤ) n, ?_⟩
    rintro ⟨⟨u', hu'⟩, ⟨t', ht'⟩⟩ hsum'
    have hu'_mem : u' ∈ liftToInt A := Finset.mem_coe.mp hu'
    rcases mem_liftToInt_iff.mp hu'_mem with ⟨a', ha', rfl⟩
    have hb' : (t' : ZMod M) ∈ B := mem_periodicComplement_iff.mp ht'
    have hsum_mod' : a' + (t' : ZMod M) = (n : ZMod M) := by
      have hc := congrArg (Int.cast : ℤ → ZMod M) hsum'
      simpa using hc
    have heq := huniq (a', (t' : ZMod M)) ⟨Finset.mem_product.mpr ⟨ha', hb'⟩, hsum_mod'⟩
    have ha_eq : a' = a := (Prod.ext_iff.mp heq).1
    subst ha_eq
    have ht_eq : t' = t := by dsimp [t]; linarith [hsum']
    exact Prod.ext rfl (Subtype.ext ht_eq)

/-- Every cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) lifts via `liftToInt A`
and `periodicComplement M B` to an $M$-periodic translational tiling of $\mathbb{Z}$. -/
theorem IsTiling.isComplement_liftToInt_periodicComplement [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) :
    AddSubgroup.IsComplement ((liftToInt A : Finset ℤ) : Set ℤ) (periodicComplement M B) :=
  isComplement_liftToInt_periodicComplement_iff.mpr h

private lemma periodic_add_mul_iff {M : ℤ} {T : Set ℤ} (hper : ∀ t : ℤ, t + M ∈ T ↔ t ∈ T)
    (t k : ℤ) : t + M * k ∈ T ↔ t ∈ T := by
  have hnat : ∀ (n : ℕ) (s : ℤ), s + M * (n : ℤ) ∈ T ↔ s ∈ T := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have hsplit : s + M * ((n + 1 : ℕ) : ℤ) = (s + M * (n : ℤ)) + M := by push_cast; ring
      rw [hsplit, hper, ih]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n t
  · rw [← hnat n (t + M * -(n : ℤ))]
    have hcancel : t + M * -(n : ℤ) + M * (n : ℤ) = t := by ring
    rw [hcancel]

/-- Reduction of an arbitrary $M$-periodic integer tiling to a cyclic tiling of
$\mathbb{Z}/M\mathbb{Z}$: if $M \ne 0$, $A_0 \subset \mathbb{Z}$ is finite, $T \subseteq \mathbb{Z}$
satisfies $T + M = T$, and $A_0 \oplus T = \mathbb{Z}$, then reduction modulo $M$ is injective on
$A_0$ and yields a subset $B \subseteq \mathbb{Z}/M\mathbb{Z}$ with $T =
\mathrm{periodicComplement}(M, B)$ and $(A_0 \bmod M) \oplus B = \mathbb{Z}/M\mathbb{Z}$. -/
theorem exists_isTiling_of_isComplement_periodic [NeZero M] {A₀ : Finset ℤ} {T : Set ℤ}
    (hper : ∀ t : ℤ, t + (M : ℤ) ∈ T ↔ t ∈ T)
    (hcomp : AddSubgroup.IsComplement (A₀ : Set ℤ) T) :
    Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A₀ ∧
      ∃ B : Finset (ZMod M),
        T = periodicComplement M B ∧
          IsTiling (A₀.image fun a : ℤ ↦ (a : ZMod M)) B := by
  classical
  have hinj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A₀ := by
    intro a₁ ha₁ a₂ ha₂ hcast
    have hzero : ((a₁ - a₂ : ℤ) : ZMod M) = 0 := by simp [hcast]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a₁ - a₂) M).mp hzero
    obtain ⟨t₀, ht₀⟩ := hcomp.nonempty_right
    have ht₁ : t₀ + (M : ℤ) * k ∈ T := (periodic_add_mul_iff hper t₀ k).mpr ht₀
    have hsum_eq : a₁ + t₀ = a₂ + (t₀ + (M : ℤ) * k) := by linarith
    have hpair := hcomp.1 (a₁ := (⟨a₁, ha₁⟩, ⟨t₀, ht₀⟩))
      (a₂ := (⟨a₂, ha₂⟩, ⟨t₀ + (M : ℤ) * k, ht₁⟩)) hsum_eq
    exact congrArg Subtype.val (Prod.ext_iff.mp hpair).1
  refine ⟨hinj, ?_⟩
  let B : Finset (ZMod M) := Finset.univ.filter fun b : ZMod M ↦ (b.val : ℤ) ∈ T
  have hT_eq : T = periodicComplement M B := by
    ext t
    rw [mem_periodicComplement_iff]
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    set b : ZMod M := (t : ZMod M)
    have hzero : ((t - (b.val : ℤ) : ℤ) : ZMod M) = 0 := by simp [b]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (t - (b.val : ℤ)) M).mp hzero
    have ht_decomp : t = (b.val : ℤ) + (M : ℤ) * k := eq_add_of_sub_eq' hk
    conv_lhs => rw [ht_decomp]
    exact periodic_add_mul_iff hper (b.val : ℤ) k
  refine ⟨B, hT_eq, ?_⟩
  rw [isTiling_iff_existsUnique]
  intro z
  obtain ⟨⟨⟨a₀, ha₀⟩, ⟨t, ht⟩⟩, hsum, huniq⟩ :=
    (AddSubgroup.isComplement_iff_existsUnique.mp hcomp) (z.val : ℤ)
  have ha_mem : (a₀ : ZMod M) ∈ A₀.image (fun a : ℤ ↦ (a : ZMod M)) :=
    Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha₀)
  have hb_mem : (t : ZMod M) ∈ B := mem_periodicComplement_iff.mp (hT_eq ▸ ht)
  have hsum_mod : (a₀ : ZMod M) + (t : ZMod M) = z := by
    have hc := congrArg (Int.cast : ℤ → ZMod M) hsum
    simpa using hc
  refine ⟨((a₀ : ZMod M), (t : ZMod M)),
    ⟨Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩, hsum_mod⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨hab', hsum'⟩
  rcases Finset.mem_product.mp hab' with ⟨ha', hb'⟩
  rcases Finset.mem_image.mp ha' with ⟨a₀', ha₀', rfl⟩
  set t' : ℤ := (z.val : ℤ) - a₀'
  have ht'_cast : (t' : ZMod M) = b' := by
    dsimp only at hsum'
    dsimp only [t']
    rw [Int.cast_sub, Int.cast_natCast, natCast_zmod_val, ← hsum', add_sub_cancel_left]
  have ht' : t' ∈ T := hT_eq.symm ▸ mem_periodicComplement_iff.mpr (ht'_cast ▸ hb')
  have heq := huniq (⟨a₀', Finset.mem_coe.mpr ha₀'⟩, ⟨t', ht'⟩) (add_sub_cancel a₀' (z.val : ℤ))
  have ha₀_eq : a₀' = a₀ := congrArg Subtype.val (Prod.ext_iff.mp heq).1
  have ht_eq : t' = t := congrArg Subtype.val (Prod.ext_iff.mp heq).2
  exact Prod.ext (congrArg (Int.cast : ℤ → ZMod M) ha₀_eq) (by rw [← ht'_cast, ht_eq])

end PeriodicIntegerTiling

/-! ### Sands's Two-Prime Subgroup Theorem -/

section SandsTwoPrime

variable {M : ℕ}

private lemma exists_prime_mem_primeFactors_dvd_of_one_notMem_divSet [NeZero M]
    {C : Finset (ZMod M)} (h1 : 1 ∉ divSet C) {x y : ZMod M} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ p ∈ M.primeFactors, p ∣ (x - y).val := by
  set d := Nat.gcd (x - y).val M
  have hd_mem : d ∈ divSet C := mem_divSet_iff.mpr ⟨x, hx, y, hy, rfl⟩
  have hd_ne1 : d ≠ 1 := fun hd1 ↦ h1 (hd1 ▸ hd_mem)
  have hd_ne0 : d ≠ 0 := Nat.gcd_ne_zero_right (NeZero.ne M)
  have hp : d.minFac.Prime := Nat.minFac_prime hd_ne1
  have hp_dvd : d.minFac ∣ d := Nat.minFac_dvd d
  exact ⟨d.minFac,
    Nat.mem_primeFactors.mpr ⟨hp, hp_dvd.trans (Nat.gcd_dvd_right _ _), NeZero.ne M⟩,
    hp_dvd.trans (Nat.gcd_dvd_left _ _)⟩

private lemma exists_prime_subset_grid_of_one_notMem_divSet [NeZero M] (hM1 : 1 < M)
    (hM2 : M.primeFactors.card ≤ 2) {C : Finset (ZMod M)} (h0C : (0 : ZMod M) ∈ C)
    (h1 : 1 ∉ divSet C) :
    ∃ p ∈ M.primeFactors, C ⊆ grid 0 p := by
  have hpos : 0 < M.primeFactors.card := (Nat.nonempty_primeFactors.mpr hM1).card_pos
  rcases (by lia : M.primeFactors.card = 1 ∨ M.primeFactors.card = 2) with hcard1 | hcard2
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ M.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp_mem
    refine ⟨p, hp_mem, fun c hc ↦ ?_⟩
    obtain ⟨r, hr_mem, hr_dvd⟩ :=
      exists_prime_mem_primeFactors_dvd_of_one_notMem_divSet h1 hc h0C
    rw [hp_eq, Finset.mem_singleton] at hr_mem
    rw [hr_mem, sub_zero] at hr_dvd
    rw [mem_grid_iff_mod_eq hpM, val_zero, Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd hr_dvd
  · obtain ⟨p, q, _, hpq_eq⟩ := Finset.card_eq_two.mp hcard2
    have hp_mem : p ∈ M.primeFactors := hpq_eq ▸ Finset.mem_insert_self p {q}
    have hq_mem : q ∈ M.primeFactors :=
      hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp_mem
    have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq_mem
    by_contra hnot
    push Not at hnot
    obtain ⟨c₁, hc₁C, hc₁p⟩ := Finset.not_subset.mp (hnot p hp_mem)
    obtain ⟨c₂, hc₂C, hc₂q⟩ := Finset.not_subset.mp (hnot q hq_mem)
    have hndvd_p1 : ¬ p ∣ c₁.val := fun hd ↦ hc₁p (by
      rw [mem_grid_iff_mod_eq hpM, val_zero, Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd hd)
    have hndvd_q2 : ¬ q ∣ c₂.val := fun hd ↦ hc₂q (by
      rw [mem_grid_iff_mod_eq hqM, val_zero, Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd hd)
    have hdvd_q1 : q ∣ c₁.val := by
      obtain ⟨r, hr_mem, hr_dvd⟩ :=
        exists_prime_mem_primeFactors_dvd_of_one_notMem_divSet h1 hc₁C h0C
      rcases Finset.mem_insert.mp (hpq_eq ▸ hr_mem) with rfl | hrq
      · exact absurd (by simpa using hr_dvd) hndvd_p1
      · simpa [Finset.mem_singleton.mp hrq] using hr_dvd
    have hdvd_p2 : p ∣ c₂.val := by
      obtain ⟨r, hr_mem, hr_dvd⟩ :=
        exists_prime_mem_primeFactors_dvd_of_one_notMem_divSet h1 hc₂C h0C
      rcases Finset.mem_insert.mp (hpq_eq ▸ hr_mem) with rfl | hrq
      · simpa using hr_dvd
      · exact absurd (by simpa [Finset.mem_singleton.mp hrq] using hr_dvd) hndvd_q2
    obtain ⟨r, hr_mem, hr_diff⟩ :=
      exists_prime_mem_primeFactors_dvd_of_one_notMem_divSet h1 hc₁C hc₂C
    rcases Finset.mem_insert.mp (hpq_eq ▸ hr_mem) with rfl | hrq
    · have hmod_eq := (mem_grid_iff_mod_eq hpM).mp ((mem_grid_iff_dvd_val_sub hpM).mpr hr_diff)
      rw [Nat.mod_eq_zero_of_dvd hdvd_p2] at hmod_eq
      exact hndvd_p1 (Nat.dvd_of_mod_eq_zero hmod_eq.symm)
    · rw [Finset.mem_singleton.mp hrq] at hr_diff
      have hmod_eq := (mem_grid_iff_mod_eq hqM).mp ((mem_grid_iff_dvd_val_sub hqM).mpr hr_diff)
      rw [Nat.mod_eq_zero_of_dvd hdvd_q1] at hmod_eq
      exact hndvd_q2 (Nat.dvd_of_mod_eq_zero hmod_eq)

/-- **Sands's Two-Prime Subgroup Theorem** (`primeFactors` form): if $M \ne 0$ has at most two
distinct prime divisors and $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ satisfies $|A| > 1$, $|B| > 1$,
and $0 \in A \cap B$, then there exists a prime divisor $p \in M.\mathrm{primeFactors}$ such that
$A \subseteq p\mathbb{Z}/M\mathbb{Z}$ or $B \subseteq p\mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.exists_prime_subset_grid_of_card_primeFactors_le_two [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) (hM : M.primeFactors.card ≤ 2)
    (hA : 1 < A.card) (hB : 1 < B.card) (h0A : (0 : ZMod M) ∈ A) (h0B : (0 : ZMod M) ∈ B) :
    ∃ p ∈ M.primeFactors, A ⊆ grid 0 p ∨ B ⊆ grid 0 p := by
  have hM_gt1 : 1 < M := by have := h.card_mul_card; nlinarith
  have h1_not_inter : 1 ∉ divSet A ∩ divSet B := by
    rw [h.divSet_inter_eq_singleton, Finset.mem_singleton]; exact hM_gt1.ne
  by_cases h1A : 1 ∈ divSet A
  · obtain ⟨p, hp, hBp⟩ := exists_prime_subset_grid_of_one_notMem_divSet hM_gt1 hM h0B
      fun h1B ↦ h1_not_inter (Finset.mem_inter.mpr ⟨h1A, h1B⟩)
    exact ⟨p, hp, Or.inr hBp⟩
  · obtain ⟨p, hp, hAp⟩ := exists_prime_subset_grid_of_one_notMem_divSet hM_gt1 hM h0A h1A
    exact ⟨p, hp, Or.inl hAp⟩

/-- **Sands's Two-Prime Subgroup Theorem (prime-power period)**: if $M = p^n$ ($M \ne 0$) for a
prime $p$ and $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ satisfies $|A| > 1$, $|B| > 1$, and
$0 \in A \cap B$, then $A \subseteq p\mathbb{Z}/M\mathbb{Z}$ or
$B \subseteq p\mathbb{Z}/M\mathbb{Z}$. -/
theorem sands_subgroup_of_prime_pow [NeZero M] {p n : ℕ} (hp : p.Prime) (hM : M = p ^ n)
    {A B : Finset (ZMod M)} (h : IsTiling A B) (hA : 1 < A.card) (hB : 1 < B.card)
    (h0A : (0 : ZMod M) ∈ A) (h0B : (0 : ZMod M) ∈ B) :
    A ⊆ grid 0 p ∨ B ⊆ grid 0 p := by
  have hsub_pf : M.primeFactors ⊆ {p} := by
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ p ^ n := hM ▸ Nat.dvd_of_mem_primeFactors hr
    exact Finset.mem_singleton.mpr
      ((hp.dvd_iff_eq hr_prime.ne_one).mp (hr_prime.dvd_of_dvd_pow hr_dvd)).symm
  have hcard_le : M.primeFactors.card ≤ 2 :=
    (Finset.card_le_card hsub_pf).trans (by simp)
  obtain ⟨r, hr, hgrid⟩ :=
    h.exists_prime_subset_grid_of_card_primeFactors_le_two hcard_le hA hB h0A h0B
  rwa [Finset.mem_singleton.mp (hsub_pf hr)] at hgrid

/-- **Sands's Two-Prime Subgroup Theorem (two-prime-power period)**: if $M = p^n q^m$ ($M \ne 0$)
for primes $p, q$ and $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ satisfies $|A| > 1$, $|B| > 1$, and
$0 \in A \cap B$, then at least one of the four subgroup inclusions
$A \subseteq p\mathbb{Z}/M\mathbb{Z}$, $A \subseteq q\mathbb{Z}/M\mathbb{Z}$,
$B \subseteq p\mathbb{Z}/M\mathbb{Z}$, or $B \subseteq q\mathbb{Z}/M\mathbb{Z}$ holds. -/
theorem sands_subgroup_of_two_primes [NeZero M] {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hM : M = p ^ n * q ^ m) {A B : Finset (ZMod M)} (h : IsTiling A B)
    (hA : 1 < A.card) (hB : 1 < B.card) (h0A : (0 : ZMod M) ∈ A) (h0B : (0 : ZMod M) ∈ B) :
    A ⊆ grid 0 p ∨ A ⊆ grid 0 q ∨ B ⊆ grid 0 p ∨ B ⊆ grid 0 q := by
  have hsub_pf : M.primeFactors ⊆ {p, q} := by
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ p ^ n * q ^ m := hM ▸ Nat.dvd_of_mem_primeFactors hr
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hr_prime.dvd_mul.mp hr_dvd with hrp | hrq
    · exact Or.inl ((hp.dvd_iff_eq hr_prime.ne_one).mp (hr_prime.dvd_of_dvd_pow hrp)).symm
    · exact Or.inr ((hq.dvd_iff_eq hr_prime.ne_one).mp (hr_prime.dvd_of_dvd_pow hrq)).symm
  have hcard_le : M.primeFactors.card ≤ 2 :=
    (Finset.card_le_card hsub_pf).trans (Finset.card_le_two)
  obtain ⟨r, hr, hgrid⟩ :=
    h.exists_prime_subset_grid_of_card_primeFactors_le_two hcard_le hA hB h0A h0B
  rcases Finset.mem_insert.mp (hsub_pf hr) with rfl | hrq
  · exact hgrid.elim Or.inl (fun hB_sub ↦ Or.inr (Or.inr (Or.inl hB_sub)))
  · rw [Finset.mem_singleton.mp hrq] at hgrid
    exact hgrid.elim (fun hA_sub ↦ Or.inr (Or.inl hA_sub))
      (fun hB_sub ↦ Or.inr (Or.inr (Or.inr hB_sub)))

end SandsTwoPrime

/-! ### Coven–Meyerowitz Two-Prime Theorem and Two-Common-Prime Tiling Theorem -/

section CovenMeyerowitzTwoPrime

/-- The full group `Finset.univ : Finset (ZMod M)` ($M \ne 0$) unconditionally satisfies the
Coven–Meyerowitz condition `(T2)`. -/
@[simp]
theorem satisfiesT2_univ {M : ℕ} [NeZero M] :
    SatisfiesT2 (Finset.univ : Finset (ZMod M)) := by
  rw [satisfiesT2_iff]
  intro S hS hcop hne
  have hprod_dvd : (∏ s ∈ S, s) ∣ M :=
    prod_dvd_of_pairwise_coprime hcop fun s hs ↦
      (mem_primePowCyclotomicDivisors_iff.mp (hS hs)).1
  obtain ⟨s₀, hs₀⟩ := hne
  have hprod_gt1 : 1 < ∏ s ∈ S, s := by
    calc 1 < s₀ := (mem_primePowCyclotomicDivisors_iff.mp (hS hs₀)).2.1.one_lt
      _ = s₀ * 1 := (mul_one s₀).symm
      _ ≤ s₀ * ∏ s ∈ S.erase s₀, s := Nat.mul_le_mul_left s₀ (Nat.one_le_iff_ne_zero.mpr
          (Finset.prod_ne_zero_iff.mpr fun s hs ↦
            (mem_primePowCyclotomicDivisors_iff.mp (hS (Finset.mem_of_mem_erase hs))).2.1.ne_zero))
      _ = ∏ s ∈ S, s := Finset.mul_prod_erase S id hs₀
  rw [setMaskPoly_univ]
  exact cyclotomic_dvd_geom_sum_of_dvd ℤ hprod_dvd hprod_gt1.ne'

private lemma satisfiesT2_and_of_card_le_one {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) (hA1 : A.card ≤ 1) :
    SatisfiesT2 A ∧ SatisfiesT2 B := by
  have hA_eq1 : A.card = 1 := le_antisymm hA1 h.nonempty_left.card_pos
  have hB_eqM : B.card = M := by
    have hmul := h.card_mul_card
    rwa [hA_eq1, one_mul] at hmul
  have hB_univ : B = Finset.univ := Finset.eq_univ_of_card B (by simpa [ZMod.card] using hB_eqM)
  refine ⟨satisfiesT2_of_card_primeFactors_le_one (by simp [hA_eq1]) h, ?_⟩
  rw [hB_univ]
  exact satisfiesT2_univ

private lemma satisfiesT2_and_of_subset_grid_step {M p : ℕ} [NeZero M] (hp : p.Prime)
    (hpM : p ∣ M) {C D : Finset (ZMod M)} (hCD : IsTiling C D) (hCp : C ⊆ grid 0 p)
    (ih : ∀ [NeZero (M / p)] {C' D' : Finset (ZMod (M / p))},
      IsTiling C' D' → C'.card = C.card → D'.card = D.card / p →
        SatisfiesT2 C' ∧ SatisfiesT2 D') :
    SatisfiesT2 C ∧ SatisfiesT2 D := by
  have : NeZero (M / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos).ne'⟩
  have hslice_til : ∀ ν < p, IsTiling (subgroupContract p C) (cosetSlice p ν D) :=
    fun ν hν ↦ hCD.cosetSlice_of_subset_grid hp hpM hCp hν
  have hcard_C' : (subgroupContract p C).card = C.card :=
    card_subgroupContract_of_subset_grid hp hpM hCp
  have hT2_C' : SatisfiesT2 (subgroupContract p C) :=
    (ih (hslice_til 0 hp.pos) hcard_C'
      (hCD.card_cosetSlice_of_subset_grid hp hpM hCp hp.pos)).1
  have hT2_D' : ∀ ν < p, SatisfiesT2 (cosetSlice p ν D) := fun ν hν ↦
    (ih (hslice_til ν hν) hcard_C' (hCD.card_cosetSlice_of_subset_grid hp hpM hCp hν)).2
  exact hCD.satisfiesT2_of_subgroupContract_and_cosetSlice hp hpM hCp hT2_C' hT2_D'

private lemma satisfiesT2_period_le_two_aux :
    ∀ M : ℕ, ∀ [NeZero M] {A B : Finset (ZMod M)},
      IsTiling A B → M.primeFactors.card ≤ 2 → SatisfiesT2 A ∧ SatisfiesT2 B := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hNe A B h hM
    by_cases hA1 : A.card ≤ 1
    · exact satisfiesT2_and_of_card_le_one h hA1
    by_cases hB1 : B.card ≤ 1
    · exact (satisfiesT2_and_of_card_le_one h.symm hB1).symm
    obtain ⟨a₀, ha₀⟩ := h.nonempty_left
    obtain ⟨b₀, hb₀⟩ := h.nonempty_right
    set A₀ := (-a₀) +ᵥ A
    set B₀ := (-b₀) +ᵥ B
    have h₀ : IsTiling A₀ B₀ := (h.vadd_left (-a₀)).vadd_right (-b₀)
    have h0A₀ : (0 : ZMod M) ∈ A₀ := by
      simpa [A₀, vadd_eq_add] using Finset.vadd_mem_vadd_finset (a := -a₀) ha₀
    have h0B₀ : (0 : ZMod M) ∈ B₀ := by
      simpa [B₀, vadd_eq_add] using Finset.vadd_mem_vadd_finset (a := -b₀) hb₀
    obtain ⟨p, hp_mem, hsub⟩ :=
      h₀.exists_prime_subset_grid_of_card_primeFactors_le_two hM
        (by simpa [A₀] using not_le.mp hA1) (by simpa [B₀] using not_le.mp hB1) h0A₀ h0B₀
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp_mem
    have hMp_lt : M / p < M := Nat.div_lt_self (NeZero.pos M) hp.one_lt
    have hMp_pf : (M / p).primeFactors.card ≤ 2 :=
      (Finset.card_le_card (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpM) (NeZero.ne M))).trans hM
    have h₀_T2 : SatisfiesT2 A₀ ∧ SatisfiesT2 B₀ := by
      rcases hsub with hAp | hBp
      · exact satisfiesT2_and_of_subset_grid_step hp hpM h₀ hAp
          fun htil _ _ ↦ ih (M / p) hMp_lt htil hMp_pf
      · exact (satisfiesT2_and_of_subset_grid_step hp hpM h₀.symm hBp
          fun htil _ _ ↦ ih (M / p) hMp_lt htil hMp_pf).symm
    rwa [satisfiesT2_vadd_iff, satisfiesT2_vadd_iff] at h₀_T2

/-- **Coven–Meyerowitz Two-Prime Theorem (period formulation)**: if $M \ne 0$ has at most two
distinct prime divisors and $A \oplus B = \mathbb{Z}/M\mathbb{Z}$, then both $A$ and $B$ satisfy
condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_card_primeFactors_period_le_two {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) (hM : M.primeFactors.card ≤ 2) :
    SatisfiesT2 A ∧ SatisfiesT2 B :=
  satisfiesT2_period_le_two_aux M h hM

private lemma satisfiesT2_and_of_not_dvd_card_step {M q : ℕ} [NeZero M] (hq : q.Prime)
    (hqM : q ∣ M) {C D : Finset (ZMod M)} (hCD : IsTiling C D) (hqC : ¬ q ∣ C.card)
    (hgcd : (Nat.gcd C.card D.card).primeFactors.card ≤ 2)
    (ih : ∀ [NeZero (M / q)] {C' D' : Finset (ZMod (M / q))},
      IsTiling C' D' → (Nat.gcd C'.card D'.card).primeFactors.card ≤ 2 →
        SatisfiesT2 C' ∧ SatisfiesT2 D') :
    SatisfiesT2 C ∧ SatisfiesT2 D := by
  have hcop : Nat.Coprime q C.card := hq.coprime_iff_not_dvd.mpr hqC
  have h_dil : IsTiling (dilateSetNat q C) D := hCD.dilateSetNat_left hcop
  have hqD : q ∣ D.card := (hq.dvd_mul.mp (hCD.card_mul_card.symm ▸ hqM)).resolve_left hqC
  have hboth : SatisfiesT2 (dilateSetNat q C) ∧ SatisfiesT2 D :=
    satisfiesT2_and_of_subset_grid_step hq hqM h_dil (dilateSetNat_subset_grid q C)
      fun htil hC' hD' ↦ ih htil (by
        rw [hC', hCD.card_dilateSetNat hcop, hD']
        have hdvd_gcd : Nat.gcd C.card (D.card / q) ∣ Nat.gcd C.card D.card :=
          Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            ((Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd hqD))
        exact (Finset.card_le_card (Nat.primeFactors_mono hdvd_gcd
          (Nat.gcd_ne_zero_left hCD.nonempty_left.card_pos.ne'))).trans hgcd)
  exact ⟨(hCD.satisfiesT2_dilateSetNat_prime_iff hq hqC).mp hboth.1, hboth.2⟩

private lemma satisfiesT2_gcd_le_two_aux :
    ∀ M : ℕ, ∀ [NeZero M] {A B : Finset (ZMod M)},
      IsTiling A B → (Nat.gcd A.card B.card).primeFactors.card ≤ 2 →
        SatisfiesT2 A ∧ SatisfiesT2 B := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hNe A B h hgcd
    by_cases hM2 : M.primeFactors.card ≤ 2
    · exact h.satisfiesT2_of_card_primeFactors_period_le_two hM2
    obtain ⟨q, hq_mem, hq_not_gcd⟩ := Finset.not_subset.mp fun hsub ↦
      hM2 ((Finset.card_le_card hsub).trans hgcd)
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq_mem
    have hMq_lt : M / q < M := Nat.div_lt_self (NeZero.pos M) hq.one_lt
    have hndvd_gcd : ¬ q ∣ Nat.gcd A.card B.card := fun hd ↦ hq_not_gcd
      (Nat.mem_primeFactors.mpr ⟨hq, hd, Nat.gcd_ne_zero_left h.nonempty_left.card_pos.ne'⟩)
    by_cases hqA : q ∣ A.card
    · exact (satisfiesT2_and_of_not_dvd_card_step hq hqM h.symm
        (fun hqB ↦ hndvd_gcd (Nat.dvd_gcd hqA hqB)) (by rwa [Nat.gcd_comm])
        fun htil hg ↦ ih (M / q) hMq_lt htil hg).symm
    · exact satisfiesT2_and_of_not_dvd_card_step hq hqM h hqA hgcd
        fun htil hg ↦ ih (M / q) hMq_lt htil hg

/-- **Two-Common-Prime Tiling Theorem**: for any $M \ne 0$ and any cyclic tiling
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$, if at most two distinct primes divide $\gcd(|A|, |B|)$, then
both $A$ and $B$ satisfy condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_card_primeFactors_gcd_le_two {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B)
    (hgcd : (Nat.gcd A.card B.card).primeFactors.card ≤ 2) :
    SatisfiesT2 A ∧ SatisfiesT2 B :=
  satisfiesT2_gcd_le_two_aux M h hgcd

/-- **Coven–Meyerowitz Two-Prime Theorem (arbitrary period, left factor)**: for arbitrary $M \ne 0$,
if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and $|A|$ has at most two distinct prime divisors, then $A$
satisfies condition `(T2)`. -/
theorem IsTiling.satisfiesT2_of_card_primeFactors_le_two {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) (hA : A.card.primeFactors.card ≤ 2) :
    SatisfiesT2 A :=
  (h.satisfiesT2_of_card_primeFactors_gcd_le_two ((Finset.card_le_card
    (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) h.nonempty_left.card_pos.ne')).trans hA)).1

/-- **Coven–Meyerowitz Two-Prime Theorem (arbitrary period, right factor)**: for arbitrary
$M \ne 0$, if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and $|B|$ has at most two distinct prime
divisors, then $B$ satisfies condition `(T2)`. -/
theorem IsTiling.satisfiesT2_right_of_card_primeFactors_le_two {M : ℕ} [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) (hB : B.card.primeFactors.card ≤ 2) :
    SatisfiesT2 B :=
  h.symm.satisfiesT2_of_card_primeFactors_le_two hB

/-- **Almost-Squarefree Period Tiling Theorem**: if at most two prime factors of $M$ ($M \ne 0$)
appear in the prime factorization of $M$ with exponent $\ge 2$ (that is, $M$ is squarefree outside
at most two primes), then every cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ satisfies
`SatisfiesT2 A` and `SatisfiesT2 B`. -/
theorem IsTiling.satisfiesT2_of_almost_squarefree {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B)
    (hsq : (M.primeFactors.filter fun p ↦ 2 ≤ M.factorization p).card ≤ 2) :
    SatisfiesT2 A ∧ SatisfiesT2 B := by
  refine h.satisfiesT2_of_card_primeFactors_gcd_le_two
    ((Finset.card_le_card fun p hp ↦ ?_).trans hsq)
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rcases Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_primeFactors hp) with ⟨hpA, hpB⟩
  have hp2_M : p ^ 2 ∣ M := by rw [sq, ← h.card_mul_card]; exact mul_dvd_mul hpA hpB
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpA.trans ⟨B.card, h.card_mul_card.symm⟩, NeZero.ne M⟩,
      (hp_prime.pow_dvd_iff_le_factorization (NeZero.ne M)).mp hp2_M⟩

/-- For any squarefree period $M \ne 0$, every cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
unconditionally satisfies `SatisfiesT2 A` and `SatisfiesT2 B`. -/
theorem IsTiling.satisfiesT2_of_squarefree {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) (hsq : Squarefree M) :
    SatisfiesT2 A ∧ SatisfiesT2 B := by
  refine h.satisfiesT2_of_almost_squarefree ?_
  have hemp : (M.primeFactors.filter fun p ↦ 2 ≤ M.factorization p) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hle
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact hp_prime.not_isUnit (hsq p
      (sq p ▸ (hp_prime.pow_dvd_iff_le_factorization (NeZero.ne M)).mpr hle))
  simp [hemp]

end CovenMeyerowitzTwoPrime

/-! ### Grid–Interval Tilings and Concrete Witnesses -/

section GridTilingsAndWitnesses

/-- For any divisor $D \mid M$ ($M \ne 0$), the $D$-grid $D\mathbb{Z}/M\mathbb{Z}$ and the
canonical residue interval $\{0, 1, \dots, D - 1\} \subseteq \mathbb{Z}/M\mathbb{Z}$ form a cyclic
tiling of $\mathbb{Z}/M\mathbb{Z}$. -/
theorem isTiling_grid_zero_image_range {M D : ℕ} [NeZero M] (hD : D ∣ M) :
    IsTiling (grid (0 : ZMod M) D) ((Finset.range D).image fun k : ℕ ↦ (k : ZMod M)) := by
  have hD_pos : 0 < D := Nat.pos_of_dvd_of_pos hD (NeZero.pos M)
  rw [isTiling_iff_existsUnique]
  intro x
  set q := x.val / D
  set r := x.val % D
  have hr_lt_D : r < D := Nat.mod_lt x.val hD_pos
  have hDq_lt_M : D * q < M :=
    (Nat.le_add_right (D * q) r).trans_lt (by rw [Nat.div_add_mod x.val D]; exact val_lt x)
  set a : ZMod M := ((D * q : ℕ) : ZMod M)
  set b : ZMod M := (r : ZMod M)
  have ha_mem : a ∈ grid (0 : ZMod M) D := by
    rw [mem_grid_iff_mod_eq hD, val_natCast_of_lt hDq_lt_M, val_zero, Nat.mul_mod_right,
      Nat.zero_mod]
  have hb_mem : b ∈ (Finset.range D).image fun k : ℕ ↦ (k : ZMod M) :=
    Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr_lt_D, rfl⟩
  have hsum : a + b = x := by
    rw [← Nat.cast_add, Nat.div_add_mod x.val D, natCast_zmod_val]
  refine ⟨(a, b), ⟨Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩, hsum⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨hab', hsum'⟩
  rcases Finset.mem_product.mp hab' with ⟨ha', hb'⟩
  rcases Finset.mem_image.mp hb' with ⟨k, hk_mem, rfl⟩
  have hk_lt_D : k < D := Finset.mem_range.mp hk_mem
  have ha'_mod : a'.val % D = 0 := by simpa [mem_grid_iff_mod_eq hD] using ha'
  have ha'_div_lt : a'.val / D < M / D :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hD]; exact val_lt a')
  have ha'_eq_mul : D * (a'.val / D) = a'.val := by
    calc D * (a'.val / D) = D * (a'.val / D) + a'.val % D := by rw [ha'_mod, add_zero]
      _ = a'.val := Nat.div_add_mod a'.val D
  have hsum_lt_M : a'.val + k < M := by
    calc a'.val + k = D * (a'.val / D) + k := by rw [ha'_eq_mul]
      _ < D * (a'.val / D) + D := Nat.add_lt_add_left hk_lt_D _
      _ = D * (a'.val / D + 1) := by ring
      _ ≤ D * (M / D) := Nat.mul_le_mul_left D (Nat.succ_le_of_lt ha'_div_lt)
      _ = M := Nat.mul_div_cancel' hD
  have hsum_val : a'.val + k = x.val := by
    rw [← val_natCast_of_lt hsum_lt_M, Nat.cast_add, natCast_zmod_val, hsum']
  have hk_eq : k = r := by
    calc k = (D * (a'.val / D) + k) % D := by
            rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk_lt_D]
      _ = x.val % D := by rw [ha'_eq_mul, hsum_val]
  have ha'_val_eq : a'.val = a.val := by
    rw [val_natCast_of_lt hDq_lt_M]
    have hdiv_eq : (D * (a'.val / D) + k) / D = x.val / D := by rw [ha'_eq_mul, hsum_val]
    rw [add_comm, Nat.add_mul_div_left k _ hD_pos, Nat.div_eq_zero_iff.mpr (Or.inr hk_lt_D),
      zero_add] at hdiv_eq
    dsimp only [q]
    rw [← hdiv_eq, ha'_eq_mul]
  exact Prod.ext (val_injective M ha'_val_eq) (by rw [hk_eq])

/-- Concrete `[Nontrivial]` positive witness on $\mathbb{Z}$: lifting the non-subgroup tile
$A = \{0, 2\}$ and complement $B = \{0, 1, 4, 5, 8, 9\}$ of `ZMod 12` yields a $12$-periodic
translational tiling $\{0, 2\} \oplus \mathrm{periodicComplement}(12, B) = \mathbb{Z}$. -/
theorem exists_isComplement_liftToInt_periodicComplement_int :
    ∃ (A B : Finset (ZMod 12)),
      liftToInt A = ({0, 2} : Finset ℤ) ∧
      AddSubgroup.IsComplement ((liftToInt A : Finset ℤ) : Set ℤ) (periodicComplement 12 B) := by
  let A : Finset (ZMod 12) := {0, 2}
  let B : Finset (ZMod 12) := {0, 1, 4, 5, 8, 9}
  have htil : IsTiling A B := by rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide
  exact ⟨A, B, by decide, htil.isComplement_liftToInt_periodicComplement⟩

/-- Concrete `[Nontrivial]` negative witness on $\mathbb{Z}$: for $A' = \{0, 4\}$ and
$B = \{0, 1, 4, 5, 8, 9\}$ in `ZMod 12`, $|A'|\,|B| = 12$ holds, yet
$\{0, 4\} \oplus \mathrm{periodicComplement}(12, B) \ne \mathbb{Z}$. -/
theorem exists_not_isComplement_liftToInt_periodicComplement_int :
    ∃ (A B : Finset (ZMod 12)),
      A.card * B.card = 12 ∧ liftToInt A = ({0, 4} : Finset ℤ) ∧
      ¬ AddSubgroup.IsComplement ((liftToInt A : Finset ℤ) : Set ℤ) (periodicComplement 12 B) := by
  let A : Finset (ZMod 12) := {0, 4}
  let B : Finset (ZMod 12) := {0, 1, 4, 5, 8, 9}
  have hnot_til : ¬ IsTiling A B := by rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide
  exact ⟨A, B, by decide, by decide,
    fun hcomp ↦ hnot_til (isComplement_liftToInt_periodicComplement_iff.mp hcomp)⟩

private lemma not_subset_grid_zero_of_mem {M : ℕ} [NeZero M] (D : ℕ) (hD : D ∣ M)
    {C : Finset (ZMod M)} {x : ZMod M} (hx : x ∈ C) (hmod : x.val % D ≠ 0) :
    ¬ C ⊆ grid 0 D := fun h ↦ by
  have hm := (mem_grid_iff_mod_eq hD).mp (h hx)
  rw [val_zero, Nat.zero_mod] at hm
  exact hmod hm

/-- Concrete `[Nontrivial]` witness for Sands's two-prime subgroup theorem on `ZMod 12`
($12 = 2^2 \cdot 3^1$): $A = \{0, 2\}$ and $B = \{0, 1, 4, 5, 8, 9\}$ satisfy `IsTiling A B`,
$1 < |A|$, $1 < |B|$, and $0 \in A \cap B$, with $A \subseteq 2\mathbb{Z}/12\mathbb{Z}$ while the
remaining three subgroup inclusions all fail. -/
theorem exists_sands_subgroup_unique_branch_zmod_twelve :
    ∃ A B : Finset (ZMod 12),
      IsTiling A B ∧ 1 < A.card ∧ 1 < B.card ∧ (0 : ZMod 12) ∈ A ∧ (0 : ZMod 12) ∈ B ∧
      A ⊆ grid 0 2 ∧ ¬ A ⊆ grid 0 3 ∧ ¬ B ⊆ grid 0 2 ∧ ¬ B ⊆ grid 0 3 := by
  let A : Finset (ZMod 12) := {0, 2}
  let B : Finset (ZMod 12) := {0, 1, 4, 5, 8, 9}
  have htil : IsTiling A B := by rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have hA2 : A ⊆ grid 0 2 := fun x hx ↦ by
    rw [mem_grid_iff_mod_eq (⟨6, rfl⟩ : (2 : ℕ) ∣ 12)]
    rcases (by simpa [A] using hx : x = 0 ∨ x = 2) with rfl | rfl <;> decide
  exact ⟨A, B, htil, by decide, by decide, by decide, by decide, hA2,
    not_subset_grid_zero_of_mem 3 ⟨4, rfl⟩ (by decide : (2 : ZMod 12) ∈ A) (by decide),
    not_subset_grid_zero_of_mem 2 ⟨6, rfl⟩ (by decide : (1 : ZMod 12) ∈ B) (by decide),
    not_subset_grid_zero_of_mem 3 ⟨4, rfl⟩ (by decide : (1 : ZMod 12) ∈ B) (by decide)⟩

/-- Hypothesis-sharpness witness for Sands's two-prime subgroup theorem on `ZMod 6`: dropping
$0 \in A$ allows the translated cyclic tiling $A = \{1, 4\}$, $B = \{0, 1, 2\}$ ($1 < |A|$,
$1 < |B|$, $0 \in B$) to violate all four subgroup inclusions into $2\mathbb{Z}/6\mathbb{Z}$ and
$3\mathbb{Z}/6\mathbb{Z}$. -/
theorem exists_not_subset_grid_of_zero_notMem_zmod_six :
    ∃ A B : Finset (ZMod 6),
      IsTiling A B ∧ 1 < A.card ∧ 1 < B.card ∧ (0 : ZMod 6) ∉ A ∧ (0 : ZMod 6) ∈ B ∧
      ¬ A ⊆ grid 0 2 ∧ ¬ A ⊆ grid 0 3 ∧ ¬ B ⊆ grid 0 2 ∧ ¬ B ⊆ grid 0 3 := by
  let A : Finset (ZMod 6) := {1, 4}
  let B : Finset (ZMod 6) := {0, 1, 2}
  have htil : IsTiling A B := by rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide
  exact ⟨A, B, htil, by decide, by decide, by decide, by decide,
    not_subset_grid_zero_of_mem 2 ⟨3, rfl⟩ (by decide : (1 : ZMod 6) ∈ A) (by decide),
    not_subset_grid_zero_of_mem 3 ⟨2, rfl⟩ (by decide : (1 : ZMod 6) ∈ A) (by decide),
    not_subset_grid_zero_of_mem 2 ⟨3, rfl⟩ (by decide : (1 : ZMod 6) ∈ B) (by decide),
    not_subset_grid_zero_of_mem 3 ⟨2, rfl⟩ (by decide : (1 : ZMod 6) ∈ B) (by decide)⟩

/-- Concrete `[Nontrivial]` non-vacuity witness for the two-common-prime and almost-squarefree
tiling theorems on `ZMod 180` ($180 = 2^2 \cdot 3^2 \cdot 5$): $A = 6\mathbb{Z}/180\mathbb{Z}$
($|A| = 30 = 2 \cdot 3 \cdot 5$, with $3$ prime factors) and $B = \{0, \dots, 5\}$ ($|B| = 6 =
2 \cdot 3$) tile `ZMod 180` (which has $3$ prime factors and two squared prime factors), while
$\gcd(|A|, |B|) = 6$ has $2$ prime factors and both $A$ and $B$ satisfy `(T2)`. -/
theorem exists_isTiling_three_prime_factors_satisfiesT2 :
    ∃ A B : Finset (ZMod 180),
      IsTiling A B ∧
      A.card.primeFactors.card = 3 ∧
      (180 : ℕ).primeFactors.card = 3 ∧
      (Nat.gcd A.card B.card).primeFactors.card = 2 ∧
      ((180 : ℕ).primeFactors.filter fun p ↦ 2 ≤ (180 : ℕ).factorization p).card = 2 ∧
      SatisfiesT2 A ∧ SatisfiesT2 B := by
  have hdvd : (6 : ℕ) ∣ 180 := ⟨30, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A : Finset (ZMod 180), A = grid 0 6 := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ :
      ∃ B : Finset (ZMod 180), B = (Finset.range 6).image fun k : ℕ ↦ (k : ZMod 180) := ⟨_, rfl⟩
  have htil : IsTiling A B := hA_def ▸ hB_def ▸ isTiling_grid_zero_image_range hdvd
  have hcardA : A.card = 30 := by rw [hA_def, card_grid 0 hdvd]
  have hcardB : B.card = 6 := by
    rw [hB_def, Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    have hlt₁ : k₁ < 180 := (Finset.mem_range.mp (Finset.mem_coe.mp hk₁)).trans_le (by decide)
    have hlt₂ : k₂ < 180 := (Finset.mem_range.mp (Finset.mem_coe.mp hk₂)).trans_le (by decide)
    exact (val_natCast_of_lt hlt₁).symm.trans
      ((congrArg ZMod.val heq).trans (val_natCast_of_lt hlt₂))
  have hp5 : Nat.Prime 5 := by decide
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]; decide
  have hpf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (30 : ℕ) = 6 * 5 from rfl, Nat.primeFactors_mul (by decide) (by decide), hpf6,
      Nat.Prime.primeFactors hp5]; decide
  have hpf180 : (180 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (180 : ℕ) = 2 ^ 2 * (3 ^ 2 * 5) from rfl,
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow_succ, Nat.primeFactors_pow_succ, Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three, Nat.Prime.primeFactors hp5]; decide
  have hpfA : A.card.primeFactors.card = 3 := by rw [hcardA, hpf30]; decide
  have hpfM : (180 : ℕ).primeFactors.card = 3 := by rw [hpf180]; decide
  have hpfGcd : (Nat.gcd A.card B.card).primeFactors.card = 2 := by
    rw [hcardA, hcardB, show Nat.gcd 30 6 = 6 by decide, hpf6]; decide
  have hfact180 : ∀ p : ℕ, (180 : ℕ).factorization p =
      (Finsupp.single 2 2 + (Finsupp.single 3 2 + Finsupp.single 5 1) : ℕ →₀ ℕ) p := fun p ↦ by
    rw [show (180 : ℕ) = 2 ^ 2 * (3 ^ 2 * 5) from rfl,
      Nat.factorization_mul (by decide) (by decide), Nat.factorization_mul (by decide) (by decide),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
      Nat.Prime.factorization hp5]
  have hsq : ((180 : ℕ).primeFactors.filter fun p ↦ 2 ≤ (180 : ℕ).factorization p).card = 2 := by
    rw [hpf180]; simp_rw [hfact180, add_apply, Finsupp.single_apply]; decide
  have hT2 := htil.satisfiesT2_of_card_primeFactors_gcd_le_two hpfGcd.le
  exact ⟨A, B, htil, hpfA, hpfM, hpfGcd, hsq, hT2.1, hT2.2⟩

end GridTilingsAndWitnesses

end ZMod
