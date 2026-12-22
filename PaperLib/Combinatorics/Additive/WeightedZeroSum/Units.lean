module

public import PaperLib.Combinatorics.Additive.WeightedZeroSum.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Unit Weight Sets, Divisibility Scaling, and Griffiths' Unit-Weighted Zero-Sum Theorem

Theory of unit weight sets $U(n) = (\mathbb{Z}/n\mathbb{Z})^\times$ and unit-square weight sets
$U(n)^2$ over cyclic residue rings $\mathbb{Z}/n\mathbb{Z}$, surjectivity of natural unit and
unit-square reduction modulo divisors, the injective divisibility-scaling additive homomorphism
$\mu_d : \mathbb{Z}/(n/d)\mathbb{Z} \hookrightarrow \mathbb{Z}/n\mathbb{Z}$ onto the kernel of
reduction modulo $d$, and Griffiths' prime-power sumset identity and composite unit-weighted
zero-sum theorem.

## Main declarations

* **Unit and unit-square weight sets and divisor projections**:
  `ZMod.unitSet`, `ZMod.instDecidablePredMemUnitSet`, `ZMod.zero_mem_unitSet_iff`,
  `ZMod.inv_mem_unitSet`, `ZMod.mem_unitSet_prime_iff`, `ZMod.mem_unitSet_prime_pow_iff`,
  `ZMod.mem_unitSet_prime_pow_iff_not_dvd`, `ZMod.mem_unitSet_iff_forall_prime_dvd`,
  `ZMod.mem_unitSet_iff_forall_prime_not_dvd`, `ZMod.image_castHom_unitSet`,
  `ZMod.isWeightedZeroSumSeq_unitSet_iff_of_coprime_mul`, `ZMod.unitSquareSet`,
  `ZMod.unitSquareSet_subset_unitSet`, `ZMod.mem_unitSquareSet_iff_isUnit_and_isSquare`,
  `ZMod.inv_mem_unitSquareSet`, `ZMod.zero_mem_unitSquareSet_iff`,
  `ZMod.image_castHom_unitSquareSet`.
* **Divisibility-scaling additive embedding**:
  `ZMod.scaleDivAddMonoidHom`, `ZMod.scaleDivAddMonoidHom_intCast`,
  `ZMod.scaleDivAddMonoidHom_natCast`, `ZMod.scaleDivAddMonoidHom_injective`,
  `ZMod.range_scaleDivAddMonoidHom`, `ZMod.exists_map_scaleDivAddMonoidHom`,
  `ZMod.exists_map_scaleDivAddMonoidHom_of_castHom_eq_zero`, `ZMod.mul_scaleDivAddMonoidHom`,
  `ZMod.isWeightedZeroSumSeq_map_scaleDivAddMonoidHom_iff`,
  `ZMod.hasWeightedZeroSumSubseq_map_scaleDivAddMonoidHom_iff`,
  `ZMod.hasWeightedZeroSumInfix_map_scaleDivAddMonoidHom_iff`,
  `ZMod.isWeightedZeroSumSeq_unitSet_map_scaleDivAddMonoidHom_iff`,
  `ZMod.hasWeightedZeroSumSubseq_unitSet_map_scaleDivAddMonoidHom_iff`,
  `ZMod.hasWeightedZeroSumInfix_unitSet_map_scaleDivAddMonoidHom_iff`.
* **Griffiths' unit sumset and unit-weighted zero-sum theorem**:
  `ZMod.exists_add_mem_unitSet_prime_pow`, `ZMod.unitSet_add_unitSet_prime_pow`,
  `ZMod.exists_add_mem_unitSet_prime`, `ZMod.unitSet_add_unitSet_prime`,
  `ZMod.isWeightedZeroSumSeq_unitSet_prime_pow`, `ZMod.isWeightedZeroSumSeq_unitSet_prime_iff`,
  `ZMod.isWeightedZeroSumSeq_unitSet_prime_iff_card_filter`,
  `ZMod.exists_unitSet_weights_apply_eq_one`, `ZMod.exists_unitSet_prime_weights_apply_eq_one`,
  `ZMod.isWeightedZeroSumSeq_unitSet_of_forall_prime_dvd`,
  `ZMod.isWeightedZeroSumSeq_unitSet_of_forall_prime_not_dvd`,
  `ZMod.isWeightedZeroSumSeq_unitSet_of_two_units`,
  `ZMod.not_unitSet_add_unitSet_two_pow_eq_univ`,
  `ZMod.not_isWeightedZeroSumSeq_unitSet_two_triple`.
-/

public section

open scoped List Pointwise

private lemma sum_fin_length_map {α β M : Type*} [AddCommMonoid M] (f : α → β) (S : List α)
    (F : Fin (S.map f).length → M) :
    ∑ i : Fin (S.map f).length, F i = ∑ j : Fin S.length, F (j.cast (List.length_map f).symm) :=
  Finset.sum_bij (fun i _ ↦ i.cast (List.length_map f)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j _ ↦ ⟨j.cast (List.length_map f).symm, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

private lemma card_filter_fin_map {α β : Type*} (f : α → β) (S : List α) (P : β → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun i : Fin (S.map f).length ↦ P (S.map f)[i]).card =
      (Finset.univ.filter fun j : Fin S.length ↦ P (f S[j])).card := by
  refine Finset.card_bij (fun i _ ↦ i.cast (List.length_map f)) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro j hj
    exact ⟨j.cast (List.length_map f).symm, by simpa using hj, rfl⟩

private lemma card_filter_fin_getElem_eq_length_filter {α : Type*} (P : α → Prop)
    [DecidablePred P] :
    ∀ S : List α,
      (Finset.univ.filter fun i : Fin S.length ↦ P S[i]).card =
        (S.filter (fun x ↦ decide (P x))).length
  | [] => by simp
  | x :: S => by
    let s := Finset.univ.filter fun i : Fin (x :: S).length ↦ P (x :: S)[i]
    let t := Finset.univ.filter fun j : Fin S.length ↦ P S[j]
    have herase : (s.erase 0).card = t.card := by
      refine Finset.card_bij (fun i hi ↦ i.pred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hi0, his⟩ := Finset.mem_erase.mp hi
        obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        simpa [s, t] using his
      · intro i₁ hi₁ i₂ hi₂ heq
        exact Fin.pred_inj.mp heq
      · intro j hj
        refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, ?_⟩, Fin.pred_succ j⟩
        simpa [s, t] using hj
    change s.card = (List.filter (fun y ↦ decide (P y)) (x :: S)).length
    have ih : t.card = (List.filter (fun y ↦ decide (P y)) S).length :=
      card_filter_fin_getElem_eq_length_filter P S
    by_cases hx : P x
    · have h0 : (0 : Fin (x :: S).length) ∈ s := by simp [s, hx]
      have hscard : s.card = t.card + 1 := by
        rw [← herase, Finset.card_erase_add_one h0]
      simp [List.filter, hx, hscard, ih]
    · have h0 : (0 : Fin (x :: S).length) ∉ s := by simp [s, hx]
      have hscard : s.card = t.card := by
        rw [← herase, Finset.erase_eq_of_notMem h0]
      simp [List.filter, hx, hscard, ih]

private lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → p ∣ n → ∃ r m : ℕ, 1 ≤ r ∧ n = p ^ r * m ∧ ¬ p ∣ m := by
  intro n
  refine Nat.strong_induction_on n fun k ih hk hpk ↦ ?_
  obtain ⟨q, rfl⟩ := hpk
  have hq0 : 0 < q := Nat.pos_of_mul_pos_left hk
  have hqk : q < p * q := lt_mul_of_one_lt_left hq0 hp.one_lt
  by_cases hpq : p ∣ q
  · obtain ⟨r, m, hr, hqm, hpm⟩ := ih q hqk hq0 hpq
    exact ⟨r + 1, m, by omega, by rw [hqm, pow_succ', mul_assoc], hpm⟩
  · exact ⟨1, q, le_rfl, by rw [pow_one], hpq⟩

namespace ZMod

/-! ### 1. Unit and unit-square weight sets and divisor projections -/

/-- The unit weight set $U(n) = \{u \in \mathbb{Z}/n\mathbb{Z} : u \text{ is a unit}\}$ of
invertible residue classes in $\mathbb{Z}/n\mathbb{Z}$. -/
def unitSet (n : ℕ) : Set (ZMod n) :=
  {u : ZMod n | IsUnit u}

theorem unitSet_def (n : ℕ) : unitSet n = {u : ZMod n | IsUnit u} := by rfl

@[grind =] theorem mem_unitSet_iff {n : ℕ} {x : ZMod n} :
    x ∈ unitSet n ↔ IsUnit x := Iff.rfl

/-- Computable decidability of membership in `ZMod.unitSet n` for every $n \in \mathbb{N}$. -/
instance instDecidablePredMemUnitSet (n : ℕ) : DecidablePred (· ∈ unitSet n) := fun x ↦
  match n, x with
  | 0, x =>
    decidable_of_iff ((x : ℤ) = 1 ∨ (x : ℤ) = -1) (by
      change (x : ℤ) = 1 ∨ (x : ℤ) = -1 ↔ IsUnit (x : ℤ)
      exact Int.isUnit_iff.symm)
  | m + 1, x =>
    decidable_of_iff (x.val.Coprime (m + 1)) (by
      change x.val.Coprime (m + 1) ↔ IsUnit x
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val])

/-- `ZMod.unitSet n` coincides with the image of $(\mathbb{Z}/n\mathbb{Z})^\times$ under
coercion. -/
theorem unitSet_eq_range_units_val (n : ℕ) :
    unitSet n = Set.range (Units.val : (ZMod n)ˣ → ZMod n) := by
  ext x
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu⟩⟩

@[simp] theorem one_mem_unitSet (n : ℕ) : (1 : ZMod n) ∈ unitSet n :=
  isUnit_one

/-- The unit weight set `ZMod.unitSet n` is nonempty for every $n \in \mathbb{N}$. -/
theorem unitSet_nonempty (n : ℕ) : (unitSet n).Nonempty :=
  ⟨1, one_mem_unitSet n⟩

/-- Zero belongs to $U(n)$ if and only if $n = 1$ (including at $n = 0$, where
$\mathbb{Z}/0\mathbb{Z} = \mathbb{Z}$). -/
@[simp] theorem zero_mem_unitSet_iff {n : ℕ} : (0 : ZMod n) ∈ unitSet n ↔ n = 1 := by
  rw [mem_unitSet_iff, isUnit_zero_iff, eq_comm, ← Nat.cast_one, ZMod.natCast_eq_zero_iff,
    Nat.dvd_one]

@[simp] theorem neg_mem_unitSet_iff {n : ℕ} {x : ZMod n} : -x ∈ unitSet n ↔ x ∈ unitSet n :=
  IsUnit.neg_iff x

theorem neg_one_mem_unitSet (n : ℕ) : (-1 : ZMod n) ∈ unitSet n :=
  isUnit_one.neg

/-- Closure of `ZMod.unitSet n` under multiplication. -/
theorem mul_mem_unitSet {n : ℕ} {x y : ZMod n} (hx : x ∈ unitSet n) (hy : y ∈ unitSet n) :
    x * y ∈ unitSet n :=
  IsUnit.mul hx hy

/-- Closure of `ZMod.unitSet n` under natural-number powers. -/
theorem pow_mem_unitSet {n : ℕ} {x : ZMod n} (hx : x ∈ unitSet n) (k : ℕ) :
    x ^ k ∈ unitSet n :=
  IsUnit.pow k hx

/-- Closure of `ZMod.unitSet n` under `ZMod` inversion `x⁻¹`. -/
theorem inv_mem_unitSet {n : ℕ} {x : ZMod n} (hx : x ∈ unitSet n) : x⁻¹ ∈ unitSet n := by
  obtain ⟨u, rfl⟩ := hx
  rw [mem_unitSet_iff, ZMod.inv_coe_unit]
  exact u⁻¹.isUnit

theorem mul_inv_of_mem_unitSet {n : ℕ} {x : ZMod n} (hx : x ∈ unitSet n) : x * x⁻¹ = 1 :=
  ZMod.mul_inv_of_unit x hx

theorem inv_mul_of_mem_unitSet {n : ℕ} {x : ZMod n} (hx : x ∈ unitSet n) : x⁻¹ * x = 1 :=
  ZMod.inv_mul_of_unit x hx

/-- Modulo a prime $p$, the units are precisely the nonzero residue classes. -/
theorem mem_unitSet_prime_iff {p : ℕ} (hp : p.Prime) {x : ZMod p} :
    x ∈ unitSet p ↔ x ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  exact isUnit_iff_ne_zero

/-- Modulo a prime power $p^r$ ($r \ge 1$), an element is a unit if and only if its canonical
projection modulo $p$ is nonzero. -/
theorem mem_unitSet_prime_pow_iff {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) {hdiv : p ∣ p ^ r}
    {x : ZMod (p ^ r)} :
    x ∈ unitSet (p ^ r) ↔ ZMod.castHom hdiv (ZMod p) x ≠ 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [mem_unitSet_iff, ZMod.isUnit_natCast_iff_not_dvd_pow hp hr, map_natCast, ne_eq,
    ZMod.natCast_eq_zero_iff]

/-- Modulo a prime power $p^r$ ($r \ge 1$), an element is a unit if and only if it is not divisible
by $p$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem mem_unitSet_prime_pow_iff_not_dvd {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {x : ZMod (p ^ r)} :
    x ∈ unitSet (p ^ r) ↔ ¬ ((p : ZMod (p ^ r)) ∣ x) := by
  have hdiv : p ∣ p ^ r := dvd_pow_self p (by omega)
  rw [mem_unitSet_prime_pow_iff hp hr (hdiv := hdiv), ZMod.natCast_dvd_iff_castHom_eq_zero hdiv]

/-- For $n > 0$, an element $x \in \mathbb{Z}/n\mathbb{Z}$ is a unit if and only if its reduction
modulo every prime divisor $p \mid n$ is nonzero. -/
theorem mem_unitSet_iff_forall_prime_dvd {n : ℕ} (hn : 0 < n) {x : ZMod n} :
    x ∈ unitSet n ↔ ∀ p : ℕ, p.Prime → ∀ hp : p ∣ n, ZMod.castHom hp (ZMod p) x ≠ 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [mem_unitSet_iff, ZMod.isUnit_iff_coprime]
  refine ⟨fun hcop p hp_prime hp h0 ↦ ?_, fun hall ↦ ?_⟩
  · rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at h0
    have h1 : p ∣ x.val.gcd n := Nat.dvd_gcd h0 hp
    rw [hcop] at h1
    exact hp_prime.not_dvd_one h1
  · by_contra hnot
    let g := x.val.gcd n
    have hg1 : g ≠ 1 := hnot
    have hgp : g.minFac.Prime := Nat.minFac_prime hg1
    have hgn : g.minFac ∣ n := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right x.val n)
    have hgx : g.minFac ∣ x.val := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left x.val n)
    refine hall g.minFac hgp hgn ?_
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hgx

/-- Divisibility form of `ZMod.mem_unitSet_iff_forall_prime_dvd`: for $n > 0$, $x \in U(n)$ holds
if and only if no prime divisor $p \mid n$ divides $x$ in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem mem_unitSet_iff_forall_prime_not_dvd {n : ℕ} (hn : 0 < n) {x : ZMod n} :
    x ∈ unitSet n ↔ ∀ p : ℕ, p.Prime → p ∣ n → ¬ ((p : ZMod n) ∣ x) := by
  rw [mem_unitSet_iff_forall_prime_dvd hn]
  exact ⟨fun h p hp hpn ↦ mt (ZMod.natCast_dvd_iff_castHom_eq_zero hpn x).mp (h p hp hpn),
    fun h p hp hpn ↦ mt (ZMod.natCast_dvd_iff_castHom_eq_zero hpn x).mpr (h p hp hpn)⟩

/-- Surjectivity of natural unit reduction: for $n \ne 0$ and $m \mid n$, the canonical projection
$\mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/m\mathbb{Z}$ maps $U(n)$ onto $U(m)$. -/
theorem image_castHom_unitSet {m n : ℕ} [NeZero n] (h : m ∣ n) :
    ZMod.castHom h (ZMod m) '' unitSet n = unitSet m := by
  ext y
  simp only [Set.mem_image, mem_unitSet_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx.map (ZMod.castHom h (ZMod m)), fun hy ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective h u
  exact ⟨(v : ZMod n), v.isUnit, congrArg Units.val hv⟩

/-- Chinese Remainder decoupling for `ZMod.unitSet` across coprime factors $n = m_1 m_2$. -/
theorem isWeightedZeroSumSeq_unitSet_iff_of_coprime_mul {n m₁ m₂ : ℕ} (hn : n = m₁ * m₂)
    (hcop : m₁.Coprime m₂) {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} {S : List (ZMod n)} :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) S ↔
      AddCommMonoid.IsWeightedZeroSumSeq (unitSet m₁) (S.map (ZMod.castHom hm₁ (ZMod m₁))) ∧
        AddCommMonoid.IsWeightedZeroSumSeq (unitSet m₂) (S.map (ZMod.castHom hm₂ (ZMod m₂))) := by
  simpa only [unitSet_def] using
    ZMod.isWeightedZeroSumSeq_isUnit_iff_of_coprime_mul hn hcop (hm₁ := hm₁) (hm₂ := hm₂)

/-- The unit-square weight set $U(n)^2 = \{u^2 : u \in U(n)\} \subseteq U(n)$ in
$\mathbb{Z}/n\mathbb{Z}$ (specializing to the subgroup $Q_p$ of nonzero quadratic residues when $p$
is an odd prime). -/
def unitSquareSet (n : ℕ) : Set (ZMod n) :=
  {y : ZMod n | ∃ u ∈ unitSet n, u ^ 2 = y}

theorem unitSquareSet_def (n : ℕ) :
    unitSquareSet n = {y : ZMod n | ∃ u ∈ unitSet n, u ^ 2 = y} := by rfl

theorem mem_unitSquareSet_iff {n : ℕ} {y : ZMod n} :
    y ∈ unitSquareSet n ↔ ∃ u ∈ unitSet n, u ^ 2 = y := Iff.rfl

/-- Every unit square is a unit: $U(n)^2 \subseteq U(n)$. -/
theorem unitSquareSet_subset_unitSet (n : ℕ) : unitSquareSet n ⊆ unitSet n := by
  rintro _ ⟨u, hu, rfl⟩
  exact pow_mem_unitSet hu 2

/-- An element of $\mathbb{Z}/n\mathbb{Z}$ lies in $U(n)^2$ if and only if it is both a unit and a
square in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem mem_unitSquareSet_iff_isUnit_and_isSquare {n : ℕ} {y : ZMod n} :
    y ∈ unitSquareSet n ↔ IsUnit y ∧ IsSquare y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu.pow 2, ⟨u, sq u⟩⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, isUnit_of_mul_isUnit_left hy, sq x⟩

@[simp] theorem one_mem_unitSquareSet (n : ℕ) : (1 : ZMod n) ∈ unitSquareSet n :=
  ⟨1, one_mem_unitSet n, one_pow 2⟩

/-- The unit-square weight set `ZMod.unitSquareSet n` is nonempty for every $n \in \mathbb{N}$. -/
theorem unitSquareSet_nonempty (n : ℕ) : (unitSquareSet n).Nonempty :=
  ⟨1, one_mem_unitSquareSet n⟩

theorem sq_mem_unitSquareSet {n : ℕ} {u : ZMod n} (hu : u ∈ unitSet n) :
    u ^ 2 ∈ unitSquareSet n :=
  ⟨u, hu, rfl⟩

/-- Closure of `ZMod.unitSquareSet n` under multiplication. -/
theorem mul_mem_unitSquareSet {n : ℕ} {x y : ZMod n} (hx : x ∈ unitSquareSet n)
    (hy : y ∈ unitSquareSet n) : x * y ∈ unitSquareSet n := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u * v, mul_mem_unitSet hu hv, mul_pow u v 2⟩

/-- Closure of `ZMod.unitSquareSet n` under `ZMod` inversion `x⁻¹`. -/
theorem inv_mem_unitSquareSet {n : ℕ} {x : ZMod n} (hx : x ∈ unitSquareSet n) :
    x⁻¹ ∈ unitSquareSet n := by
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hx
  refine ⟨(v : ZMod n)⁻¹, inv_mem_unitSet v.isUnit, ?_⟩
  rw [ZMod.inv_coe_unit, ← Units.val_pow_eq_pow_val, inv_pow, ← ZMod.inv_coe_unit,
    Units.val_pow_eq_pow_val]

/-- Zero belongs to $U(n)^2$ if and only if $n = 1$. -/
@[simp] theorem zero_mem_unitSquareSet_iff {n : ℕ} : (0 : ZMod n) ∈ unitSquareSet n ↔ n = 1 := by
  refine ⟨fun h ↦ zero_mem_unitSet_iff.mp (unitSquareSet_subset_unitSet n h), ?_⟩
  rintro rfl
  exact Subsingleton.elim (1 : ZMod 1) 0 ▸ one_mem_unitSquareSet 1

/-- Surjectivity of natural unit-square reduction: for $n \ne 0$ and $m \mid n$, the canonical
projection $\mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/m\mathbb{Z}$ maps $U(n)^2$ onto $U(m)^2$. -/
theorem image_castHom_unitSquareSet {m n : ℕ} [NeZero n] (h : m ∣ n) :
    ZMod.castHom h (ZMod m) '' unitSquareSet n = unitSquareSet m := by
  ext y
  simp only [Set.mem_image, mem_unitSquareSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨ZMod.castHom h (ZMod m) u, by rw [← image_castHom_unitSet h]; exact ⟨u, hu, rfl⟩,
      (map_pow _ u 2).symm⟩
  · rintro ⟨v, hv, rfl⟩
    rw [← image_castHom_unitSet h] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u ^ 2, ⟨u, hu, rfl⟩, map_pow _ u 2⟩

/-! ### 2. Divisibility-scaling additive embedding -/

section ScaleDiv

variable {d n : ℕ} [NeZero n]

private lemma neZero_div_of_dvd (hd : d ∣ n) : NeZero (n / d) :=
  ⟨fun h0 ↦ by
    have hd0 : d ≠ 0 := fun hd0 ↦ NeZero.ne n (zero_dvd_iff.mp (hd0 ▸ hd))
    have hlt : n < d := (Nat.div_eq_zero_iff.mp h0).resolve_left hd0
    exact (Nat.le_of_dvd (NeZero.pos n) hd).not_gt hlt⟩

/-- For $d \mid n$ ($n \ne 0$), the injective divisibility-scaling additive homomorphism
$\mu_d : \mathbb{Z}/(n/d)\mathbb{Z} \to_+ \mathbb{Z}/n\mathbb{Z}$ sending
$y + (n/d)\mathbb{Z} \mapsto d y + n\mathbb{Z}$. -/
def scaleDivAddMonoidHom (hd : d ∣ n) : ZMod (n / d) →+ ZMod n where
  toFun y := (d : ZMod n) * (y.val : ZMod n)
  map_zero' := by simp
  map_add' x y := by
    have : NeZero (n / d) := neZero_div_of_dvd hd
    rw [ZMod.val_add, ← Nat.cast_mul, ← Nat.mul_mod_mul_left, Nat.mul_div_cancel' hd,
      ZMod.natCast_mod]
    push_cast
    ring

theorem scaleDivAddMonoidHom_apply_val (hd : d ∣ n) (y : ZMod (n / d)) :
    scaleDivAddMonoidHom hd y = (d : ZMod n) * (y.val : ZMod n) := by
  rfl

theorem scaleDivAddMonoidHom_def (hd : d ∣ n) :
    ⇑(scaleDivAddMonoidHom hd) = fun y : ZMod (n / d) ↦ (d : ZMod n) * (y.val : ZMod n) := by
  rfl

@[simp, grind =] theorem scaleDivAddMonoidHom_natCast (hd : d ∣ n) (k : ℕ) :
    scaleDivAddMonoidHom hd (k : ZMod (n / d)) = (d : ZMod n) * (k : ZMod n) := by
  rw [scaleDivAddMonoidHom_apply_val, ZMod.val_natCast, ← Nat.cast_mul, ← Nat.mul_mod_mul_left,
    Nat.mul_div_cancel' hd, ZMod.natCast_mod, Nat.cast_mul]

@[simp] theorem scaleDivAddMonoidHom_one (hd : d ∣ n) :
    scaleDivAddMonoidHom hd 1 = (d : ZMod n) := by
  simpa using scaleDivAddMonoidHom_natCast hd 1

@[simp, grind =] theorem scaleDivAddMonoidHom_intCast (hd : d ∣ n) (k : ℤ) :
    scaleDivAddMonoidHom hd (k : ZMod (n / d)) = (d : ZMod n) * (k : ZMod n) := by
  cases k with
  | ofNat m => simp
  | negSucc m =>
    rw [Int.cast_negSucc, map_neg, scaleDivAddMonoidHom_natCast, Int.cast_negSucc, mul_neg]

/-- Injectivity of $\mu_d : \mathbb{Z}/(n/d)\mathbb{Z} \to_+ \mathbb{Z}/n\mathbb{Z}$ for $d \mid n$
and $n \ne 0$. -/
theorem scaleDivAddMonoidHom_injective (hd : d ∣ n) :
    Function.Injective (scaleDivAddMonoidHom hd) := by
  have : NeZero (n / d) := neZero_div_of_dvd hd
  refine (injective_iff_map_eq_zero (scaleDivAddMonoidHom hd)).mpr fun y hy ↦ ?_
  rw [scaleDivAddMonoidHom_apply_val, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hy
  have hd_pos : 0 < d :=
    Nat.pos_of_ne_zero fun hd0 ↦ NeZero.ne n (zero_dvd_iff.mp (hd0 ▸ hd))
  have hdvd : n / d ∣ y.val :=
    Nat.dvd_of_mul_dvd_mul_left hd_pos ((Nat.mul_div_cancel' hd).symm ▸ hy)
  have hval0 : y.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd y.val_lt
  rw [← ZMod.natCast_zmod_val y, hval0, Nat.cast_zero]

theorem natCast_dvd_scaleDivAddMonoidHom (hd : d ∣ n) (y : ZMod (n / d)) :
    (d : ZMod n) ∣ scaleDivAddMonoidHom hd y := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(k : ZMod n), scaleDivAddMonoidHom_intCast hd k⟩

theorem castHom_scaleDivAddMonoidHom (hd : d ∣ n) (y : ZMod (n / d)) :
    ZMod.castHom hd (ZMod d) (scaleDivAddMonoidHom hd y) = 0 :=
  (ZMod.natCast_dvd_iff_castHom_eq_zero hd _).mp (natCast_dvd_scaleDivAddMonoidHom hd y)

@[simp] theorem cast_scaleDivAddMonoidHom (hd : d ∣ n) (y : ZMod (n / d)) :
    ((scaleDivAddMonoidHom hd y).cast : ZMod d) = 0 :=
  castHom_scaleDivAddMonoidHom hd y

/-- The image of $\mu_d$ is precisely the principal ideal $(d) = \ker(f_{n \mid d})$ in
$\mathbb{Z}/n\mathbb{Z}$. -/
theorem range_scaleDivAddMonoidHom (hd : d ∣ n) :
    Set.range (scaleDivAddMonoidHom hd) = {x : ZMod n | (d : ZMod n) ∣ x} := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact natCast_dvd_scaleDivAddMonoidHom hd y
  · rintro ⟨z, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(k : ZMod (n / d)), scaleDivAddMonoidHom_intCast hd k⟩

/-- Any list $S$ in $\mathbb{Z}/n\mathbb{Z}$ whose terms are all divisible by $d$ lifts uniquely to
a list $T$ in $\mathbb{Z}/(n/d)\mathbb{Z}$ with $S = T.\mathrm{map}(\mu_d)$. -/
theorem exists_map_scaleDivAddMonoidHom (hd : d ∣ n) {S : List (ZMod n)}
    (hS : ∀ x ∈ S, (d : ZMod n) ∣ x) :
    ∃ T : List (ZMod (n / d)), S = T.map (scaleDivAddMonoidHom hd) := by
  induction S with
  | nil => exact ⟨[], rfl⟩
  | cons x S ih =>
    have hx : x ∈ Set.range (scaleDivAddMonoidHom hd) := by
      rw [range_scaleDivAddMonoidHom hd]
      exact hS x List.mem_cons_self
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨T, rfl⟩ := ih fun z hz ↦ hS z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: T, rfl⟩

/-- Kernel-phrased list lift along $\mu_d$: if every entry of $S$ vanishes modulo $d$, then
$S = T.\mathrm{map}(\mu_d)$ for some list $T$ in $\mathbb{Z}/(n/d)\mathbb{Z}$. -/
theorem exists_map_scaleDivAddMonoidHom_of_castHom_eq_zero (hd : d ∣ n) {S : List (ZMod n)}
    (hS : ∀ x ∈ S, ZMod.castHom hd (ZMod d) x = 0) :
    ∃ T : List (ZMod (n / d)), S = T.map (scaleDivAddMonoidHom hd) :=
  exists_map_scaleDivAddMonoidHom hd fun x hx ↦
    (ZMod.natCast_dvd_iff_castHom_eq_zero hd x).mpr (hS x hx)

/-- Scalar equivariance of $\mu_d$: $a \cdot \mu_d(y) = \mu_d(f_{n \mid (n/d)}(a) \cdot y)$ for all
$a \in \mathbb{Z}/n\mathbb{Z}$ and $y \in \mathbb{Z}/(n/d)\mathbb{Z}$. -/
theorem mul_scaleDivAddMonoidHom (hd : d ∣ n) (a : ZMod n) (y : ZMod (n / d)) :
    a * scaleDivAddMonoidHom hd y =
      scaleDivAddMonoidHom hd (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) a * y) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
  rw [scaleDivAddMonoidHom_intCast, map_intCast, ← Int.cast_mul, scaleDivAddMonoidHom_intCast,
    Int.cast_mul, mul_left_comm]

/-- Equivariant zero-sum equivalence along $\mu_d$ for any weight sets $A \subseteq
\mathbb{Z}/n\mathbb{Z}$ and $B = f_{n \mid (n/d)}(A) \subseteq \mathbb{Z}/(n/d)\mathbb{Z}$. -/
theorem isWeightedZeroSumSeq_map_scaleDivAddMonoidHom_iff (hd : d ∣ n) {A : Set (ZMod n)}
    {B : Set (ZMod (n / d))}
    (hB : ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) '' A = B)
    {T : List (ZMod (n / d))} :
    AddCommMonoid.IsWeightedZeroSumSeq A (T.map (scaleDivAddMonoidHom hd)) ↔
      AddCommMonoid.IsWeightedZeroSumSeq B T := by
  rw [AddCommMonoid.isWeightedZeroSumSeq_iff_fin, AddCommMonoid.isWeightedZeroSumSeq_iff_fin]
  let π := ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d))
  have hget : ∀ j : Fin T.length,
      (T.map (scaleDivAddMonoidHom hd))[j.cast (List.length_map (scaleDivAddMonoidHom hd)).symm] =
        scaleDivAddMonoidHom hd T[j] := fun j ↦ by simp
  refine ⟨?_, ?_⟩
  · rintro ⟨hTne, w, hwA, hsum⟩
    refine ⟨by simpa using hTne,
      fun j ↦ π (w (j.cast (List.length_map (scaleDivAddMonoidHom hd)).symm)),
      fun j ↦ hB ▸ ⟨_, hwA _, rfl⟩, ?_⟩
    apply scaleDivAddMonoidHom_injective hd
    rw [map_zero, map_sum, ← hsum, sum_fin_length_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hget j, smul_eq_mul, smul_eq_mul]
    exact (mul_scaleDivAddMonoidHom hd _ T[j]).symm
  · rintro ⟨hTne, w', hw'B, hsum'⟩
    have hex : ∀ j : Fin T.length, ∃ a ∈ A, π a = w' j := fun j ↦ by
      simpa only [← hB, Set.mem_image] using hw'B j
    choose u huA hu_eq using hex
    refine ⟨by simpa using hTne,
      fun i ↦ u (i.cast (List.length_map (scaleDivAddMonoidHom hd))),
      fun i ↦ huA _, ?_⟩
    rw [sum_fin_length_map]
    calc
      ∑ j : Fin T.length, u j • (T.map (scaleDivAddMonoidHom hd))[j.cast _]
          = ∑ j : Fin T.length, scaleDivAddMonoidHom hd (w' j • T[j]) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hget j, smul_eq_mul, smul_eq_mul, mul_scaleDivAddMonoidHom hd (u j) T[j], hu_eq j]
      _ = scaleDivAddMonoidHom hd (∑ j : Fin T.length, w' j • T[j]) :=
            (map_sum (scaleDivAddMonoidHom hd) _ _).symm
      _ = 0 := by rw [hsum', map_zero]

/-- Equivariant weighted zero-sum subsequence equivalence along $\mu_d$. -/
theorem hasWeightedZeroSumSubseq_map_scaleDivAddMonoidHom_iff (hd : d ∣ n) {A : Set (ZMod n)}
    {B : Set (ZMod (n / d))}
    (hB : ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) '' A = B)
    {T : List (ZMod (n / d))} :
    AddCommMonoid.HasWeightedZeroSumSubseq A (T.map (scaleDivAddMonoidHom hd)) ↔
      AddCommMonoid.HasWeightedZeroSumSubseq B T := by
  rw [AddCommMonoid.hasWeightedZeroSumSubseq_iff, AddCommMonoid.hasWeightedZeroSumSubseq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨U', hU'sub, hU'wzs⟩
    obtain ⟨U, hUsub, rfl⟩ := List.sublist_map_iff.mp hU'sub
    exact ⟨U, hUsub, (isWeightedZeroSumSeq_map_scaleDivAddMonoidHom_iff hd hB).mp hU'wzs⟩
  · rintro ⟨U, hUsub, hUwzs⟩
    exact ⟨U.map (scaleDivAddMonoidHom hd), hUsub.map _,
      (isWeightedZeroSumSeq_map_scaleDivAddMonoidHom_iff hd hB).mpr hUwzs⟩

/-- Equivariant weighted zero-sum infix equivalence along $\mu_d$. -/
theorem hasWeightedZeroSumInfix_map_scaleDivAddMonoidHom_iff (hd : d ∣ n) {A : Set (ZMod n)}
    {B : Set (ZMod (n / d))}
    (hB : ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) '' A = B)
    {T : List (ZMod (n / d))} :
    AddCommMonoid.HasWeightedZeroSumInfix A (T.map (scaleDivAddMonoidHom hd)) ↔
      AddCommMonoid.HasWeightedZeroSumInfix B T := by
  rw [AddCommMonoid.hasWeightedZeroSumInfix_iff, AddCommMonoid.hasWeightedZeroSumInfix_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨U', hU'inf, hU'wzs⟩
    obtain ⟨U, hUinf, rfl⟩ := List.infix_map_iff.mp hU'inf
    exact ⟨U, hUinf, (isWeightedZeroSumSeq_map_scaleDivAddMonoidHom_iff hd hB).mp hU'wzs⟩
  · rintro ⟨U, hUinf, hUwzs⟩
    exact ⟨U.map (scaleDivAddMonoidHom hd), hUinf.map _,
      (isWeightedZeroSumSeq_map_scaleDivAddMonoidHom_iff hd hB).mpr hUwzs⟩

/-- Unit-weighted zero-sum sequence transfer along $\mu_d$: $T.\mathrm{map}(\mu_d)$ is
$U(n)$-weighted zero-sum if and only if $T$ is $U(n/d)$-weighted zero-sum. -/
@[simp] theorem isWeightedZeroSumSeq_unitSet_map_scaleDivAddMonoidHom_iff (hd : d ∣ n)
    {T : List (ZMod (n / d))} :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) (T.map (scaleDivAddMonoidHom hd)) ↔
      AddCommMonoid.IsWeightedZeroSumSeq (unitSet (n / d)) T :=
  isWeightedZeroSumSeq_map_scaleDivAddMonoidHom_iff hd
    (image_castHom_unitSet (Nat.div_dvd_of_dvd hd))

/-- Unit-weighted zero-sum subsequence transfer along $\mu_d$. -/
@[simp] theorem hasWeightedZeroSumSubseq_unitSet_map_scaleDivAddMonoidHom_iff (hd : d ∣ n)
    {T : List (ZMod (n / d))} :
    AddCommMonoid.HasWeightedZeroSumSubseq (unitSet n) (T.map (scaleDivAddMonoidHom hd)) ↔
      AddCommMonoid.HasWeightedZeroSumSubseq (unitSet (n / d)) T :=
  hasWeightedZeroSumSubseq_map_scaleDivAddMonoidHom_iff hd
    (image_castHom_unitSet (Nat.div_dvd_of_dvd hd))

/-- Unit-weighted zero-sum infix transfer along $\mu_d$. -/
@[simp] theorem hasWeightedZeroSumInfix_unitSet_map_scaleDivAddMonoidHom_iff (hd : d ∣ n)
    {T : List (ZMod (n / d))} :
    AddCommMonoid.HasWeightedZeroSumInfix (unitSet n) (T.map (scaleDivAddMonoidHom hd)) ↔
      AddCommMonoid.HasWeightedZeroSumInfix (unitSet (n / d)) T :=
  hasWeightedZeroSumInfix_map_scaleDivAddMonoidHom_iff hd
    (image_castHom_unitSet (Nat.div_dvd_of_dvd hd))

end ScaleDiv

/-! ### 3. Griffiths' unit sumset and unit-weighted zero-sum theorem -/

/-- Every residue class modulo an odd prime power $p^r$ ($r \ge 1$) is a sum of two units in
$U(p^r)$. -/
theorem exists_add_mem_unitSet_prime_pow {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    (z : ZMod (p ^ r)) : ∃ u ∈ unitSet (p ^ r), ∃ v ∈ unitSet (p ^ r), u + v = z := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd
    have := hp.two_le
    omega
  have hdiv : p ∣ p ^ r := dvd_pow_self p (by omega)
  let π := ZMod.castHom hdiv (ZMod p)
  by_cases h1 : π z = 1
  · have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h20)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hu : (2 : ZMod (p ^ r)) ∈ unitSet (p ^ r) := by
      refine (mem_unitSet_prime_pow_iff hp hr (hdiv := hdiv)).mpr ?_
      change π 2 ≠ 0
      rw [map_ofNat]
      exact h2_ne
    have hv : z - 2 ∈ unitSet (p ^ r) := by
      refine (mem_unitSet_prime_pow_iff hp hr (hdiv := hdiv)).mpr ?_
      have hval : π (z - 2) = -1 := by
        rw [map_sub, h1, map_ofNat]
        ring
      rw [hval]
      exact neg_ne_zero.mpr one_ne_zero
    exact ⟨2, hu, z - 2, hv, add_sub_cancel 2 z⟩
  · have hv : z - 1 ∈ unitSet (p ^ r) := by
      refine (mem_unitSet_prime_pow_iff hp hr (hdiv := hdiv)).mpr ?_
      rw [map_sub, map_one]
      exact sub_ne_zero.mpr h1
    exact ⟨1, one_mem_unitSet _, z - 1, hv, add_sub_cancel 1 z⟩

/-- Griffiths' prime-power unit sumset identity: $U(p^r) + U(p^r) = \mathbb{Z}/p^r\mathbb{Z}$ for
every odd prime $p$ and $r \ge 1$. -/
theorem unitSet_add_unitSet_prime_pow {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) :
    unitSet (p ^ r) + unitSet (p ^ r) = Set.univ := by
  ext z
  simp only [Set.mem_add, Set.mem_univ, iff_true]
  exact exists_add_mem_unitSet_prime_pow hp hodd hr z

/-- Prime-modulus specialization of `ZMod.exists_add_mem_unitSet_prime_pow`. -/
theorem exists_add_mem_unitSet_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (z : ZMod p) :
    ∃ u ∈ unitSet p, ∃ v ∈ unitSet p, u + v = z := by
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  obtain ⟨u, hu, v, hv, huv⟩ := exists_add_mem_unitSet_prime_pow hp hodd le_rfl (e.symm z)
  exact ⟨e u, hu.map e, e v, hv.map e, by rw [← map_add, huv, e.apply_symm_apply]⟩

/-- Prime-modulus specialization of `ZMod.unitSet_add_unitSet_prime_pow`:
$U(p) + U(p) = \mathbb{Z}/p\mathbb{Z}$ for every odd prime $p$. -/
theorem unitSet_add_unitSet_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    unitSet p + unitSet p = Set.univ := by
  ext z
  simp only [Set.mem_add, Set.mem_univ, iff_true]
  exact exists_add_mem_unitSet_prime hp hodd z

/-- Griffiths' prime-power lemma: for any odd prime $p$ and $r \ge 1$, every sequence $S$ in
$\mathbb{Z}/p^r\mathbb{Z}$ with at least two entries in $U(p^r)$ is a $U(p^r)$-weighted zero-sum
sequence. -/
theorem isWeightedZeroSumSeq_unitSet_prime_pow {p r : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hr : 1 ≤ r) {S : List (ZMod (p ^ r))}
    (hunits : 2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i] ∈ unitSet (p ^ r)).card) :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSet (p ^ r)) S := by
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two hunits)
  have hu₁ : S[i₁] ∈ unitSet (p ^ r) := (Finset.mem_filter.mp hi₁).2
  have hu₂ : S[i₂] ∈ unitSet (p ^ r) := (Finset.mem_filter.mp hi₂).2
  have hSne : S ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i₁.isLt)
  let rest : ZMod (p ^ r) := ∑ i ∈ (Finset.univ.erase i₁).erase i₂, S[i]
  obtain ⟨v₁, hv₁, v₂, hv₂, hvsum⟩ := exists_add_mem_unitSet_prime_pow hp hodd hr (-rest)
  refine AddCommMonoid.isWeightedZeroSumSeq_iff_fin.mpr
    ⟨hSne, fun i ↦ if i = i₁ then v₁ * S[i₁]⁻¹ else if i = i₂ then v₂ * S[i₂]⁻¹ else 1, ?_, ?_⟩
  · intro i
    dsimp only
    by_cases h₁ : i = i₁
    · simp only [h₁, ↓reduceIte]
      exact mul_mem_unitSet hv₁ (inv_mem_unitSet hu₁)
    · by_cases h₂ : i = i₂
      · subst h₂
        simp only [hne.symm, ↓reduceIte]
        exact mul_mem_unitSet hv₂ (inv_mem_unitSet hu₂)
      · simp only [h₁, h₂, ↓reduceIte]
        exact one_mem_unitSet _
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
    have hterm₁ : (if i₁ = i₁ then v₁ * S[i₁]⁻¹ else if i₁ = i₂ then v₂ * S[i₂]⁻¹ else 1) •
        S[i₁] = v₁ := by
      simp only [↓reduceIte, smul_eq_mul, mul_assoc, inv_mul_of_mem_unitSet hu₁, mul_one]
    have hterm₂ : (if i₂ = i₁ then v₁ * S[i₁]⁻¹ else if i₂ = i₂ then v₂ * S[i₂]⁻¹ else 1) •
        S[i₂] = v₂ := by
      simp only [hne.symm, ↓reduceIte, smul_eq_mul, mul_assoc, inv_mul_of_mem_unitSet hu₂, mul_one]
    have hrest :
        ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
          (if i = i₁ then v₁ * S[i₁]⁻¹ else if i = i₂ then v₂ * S[i₂]⁻¹ else 1) • S[i] = rest := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi₂' : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have hi₁' : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hi₁', hi₂']
    rw [hterm₁, hterm₂, hrest, ← add_assoc, hvsum, neg_add_cancel]

/-- Prime-modulus characterization: for an odd prime $p$, a nonempty sequence $S$ in
$\mathbb{Z}/p\mathbb{Z}$ is $U(p)$-weighted zero-sum if and only if the number of nonzero entries
of $S$ is not equal to $1$. -/
theorem isWeightedZeroSumSeq_unitSet_prime_iff {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : List (ZMod p)} (hS : S ≠ []) :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSet p) S ↔ (S.filter (· ≠ 0)).length ≠ 1 := by
  let L := S.filter (· ≠ 0)
  by_cases hL : L = []
  · have hall0 : ∀ x ∈ S, x = 0 := fun x hx ↦ by
      simpa using List.filter_eq_nil_iff.mp hL x hx
    have hsum0 : (S.map ((1 : ZMod p) • ·)).sum = 0 :=
      List.sum_eq_zero fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        simp [hall0 x hx]
    have hwzs : AddCommMonoid.IsWeightedZeroSumSeq (unitSet p) S :=
      AddCommMonoid.isWeightedZeroSumSeq_of_const_weight hS (one_mem_unitSet p) hsum0
    have hlen : L.length ≠ 1 := by simp [hL]
    exact iff_of_true hwzs hlen
  · rw [← AddCommMonoid.isWeightedZeroSumSeq_filter_ne_zero_iff (unitSet_nonempty p) hL]
    change AddCommMonoid.IsWeightedZeroSumSeq (unitSet p) L ↔ L.length ≠ 1
    by_cases hlen1 : L.length = 1
    · obtain ⟨x, hxL⟩ := List.length_eq_one_iff.mp hlen1
      have hx0 : x ≠ 0 := by
        have hxmem : x ∈ L := hxL ▸ List.mem_singleton_self x
        simpa [L] using (List.mem_filter.mp hxmem).2
      rw [hxL]
      simp only [List.length_singleton, ne_self_iff_false, iff_false,
        AddCommMonoid.isWeightedZeroSumSeq_singleton_iff]
      rintro ⟨a, ha, hax⟩
      have hunit : a * x ∈ unitSet p := mul_mem_unitSet ha ((mem_unitSet_prime_iff hp).mpr hx0)
      exact (mem_unitSet_prime_iff hp).mp hunit (by simpa [smul_eq_mul] using hax)
    · refine iff_of_true ?_ hlen1
      have hlen_pos : 0 < L.length := List.length_pos_iff.mpr hL
      have hlen2 : 2 ≤ L.length := by omega
      let e : ZMod p ≃+* ZMod (p ^ 1) := ZMod.ringEquivCongr (pow_one p).symm
      have himg : (⇑e '' unitSet p) = unitSet (p ^ 1) := by
        ext y
        simp only [Set.mem_image, mem_unitSet_iff]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx.map e,
          fun hy ↦ ⟨e.symm y, hy.map e.symm, e.apply_symm_apply y⟩⟩
      rw [← RingEquiv.isWeightedZeroSumSeq_map_iff e, himg]
      refine isWeightedZeroSumSeq_unitSet_prime_pow hp hodd le_rfl ?_
      rw [card_filter_fin_map]
      have hall_unit : ∀ i : Fin L.length, e L[i] ∈ unitSet (p ^ 1) := by
        intro i
        have hLi_ne : L[i] ≠ 0 := by
          have hmem : L[i] ∈ L := List.getElem_mem i.isLt
          simpa [L] using (List.mem_filter.mp hmem).2
        have hLi_unit : L[i] ∈ unitSet p := (mem_unitSet_prime_iff hp).mpr hLi_ne
        exact himg ▸ ⟨L[i], hLi_unit, rfl⟩
      have hfilt : (Finset.univ.filter fun j : Fin L.length ↦ e L[j] ∈ unitSet (p ^ 1)) =
          Finset.univ := Finset.filter_true_of_mem fun j _ ↦ hall_unit j
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      exact hlen2

/-- `Finset.card` variant of `ZMod.isWeightedZeroSumSeq_unitSet_prime_iff`. -/
theorem isWeightedZeroSumSeq_unitSet_prime_iff_card_filter {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : List (ZMod p)} (hS : S ≠ []) :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSet p) S ↔
      (Finset.univ.filter fun i : Fin S.length ↦ S[i] ≠ 0).card ≠ 1 := by
  rw [isWeightedZeroSumSeq_unitSet_prime_iff hp hodd hS,
    card_filter_fin_getElem_eq_length_filter (fun x : ZMod p ↦ x ≠ 0) S]

/-- Weight normalization for `ZMod.unitSet n`: any $U(n)$-weighted zero-sum sequence $S$ admits
unit weights summing to $0$ with $w(i_0) = 1$ at any prescribed index $i_0$. -/
theorem exists_unitSet_weights_apply_eq_one {n : ℕ} {S : List (ZMod n)}
    (hS : AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) S) (i₀ : Fin S.length) :
    ∃ w : Fin S.length → ZMod n,
      (∀ i, w i ∈ unitSet n) ∧ ∑ i : Fin S.length, w i • S[i] = 0 ∧ w i₀ = 1 := by
  obtain ⟨-, u, hu, hsum⟩ := AddCommMonoid.isWeightedZeroSumSeq_iff_fin.mp hS
  refine ⟨fun i ↦ (u i₀)⁻¹ * u i,
    fun i ↦ mul_mem_unitSet (inv_mem_unitSet (hu i₀)) (hu i), ?_,
    inv_mul_of_mem_unitSet (hu i₀)⟩
  calc
    ∑ i : Fin S.length, ((u i₀)⁻¹ * u i) • S[i]
        = (u i₀)⁻¹ * ∑ i : Fin S.length, u i • S[i] := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_assoc]
    _ = 0 := by rw [hsum, mul_zero]

/-- Prime-modulus prescribed-weight lemma: whenever $S$ in $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime) is
a $U(p)$-weighted zero-sum sequence and $i_0$ is any index of $S$, there exist unit weights
$w : \mathrm{Fin}\,S.\mathrm{length} \to \mathbb{Z}/p\mathbb{Z}$ in $U(p)$ with
$\sum_i w(i) \cdot S[i] = 0$ and $w(i_0) = 1$. -/
theorem exists_unitSet_prime_weights_apply_eq_one {p : ℕ} (hp : p.Prime) {S : List (ZMod p)}
    (hS : AddCommMonoid.IsWeightedZeroSumSeq (unitSet p) S) (i₀ : Fin S.length) :
    ∃ w : Fin S.length → ZMod p,
      (∀ i, w i ∈ unitSet p) ∧ ∑ i : Fin S.length, w i • S[i] = 0 ∧ w i₀ = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨-, u, hu, hsum⟩ := AddCommMonoid.isWeightedZeroSumSeq_iff_fin.mp hS
  have hu₀ : u i₀ ≠ 0 := (mem_unitSet_prime_iff hp).mp (hu i₀)
  refine ⟨fun i ↦ (u i₀)⁻¹ * u i,
    fun i ↦ (mem_unitSet_prime_iff hp).mpr
      (mul_ne_zero (inv_ne_zero hu₀) ((mem_unitSet_prime_iff hp).mp (hu i))), ?_,
    inv_mul_cancel₀ hu₀⟩
  calc
    ∑ i : Fin S.length, ((u i₀)⁻¹ * u i) • S[i]
        = (u i₀)⁻¹ * ∑ i : Fin S.length, u i • S[i] := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_assoc]
    _ = 0 := by rw [hsum, mul_zero]

/-- Composite odd Chinese Remainder lifting of Griffiths' theorem: for every odd $n > 1$, if for
each prime divisor $p \mid n$ at least two indices $i$ of $S$ have nonzero reduction modulo $p$,
then $S$ is a $U(n)$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_unitSet_of_forall_prime_dvd {n : ℕ} (hn_odd : Odd n) (hn1 : 1 < n)
    {S : List (ZMod n)}
    (hcop : ∀ p : ℕ, p.Prime → ∀ hp : p ∣ n,
      2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ ZMod.castHom hp (ZMod p) S[i] ≠ 0).card) :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) S := by
  revert hn_odd hn1 S
  refine Nat.strong_induction_on n fun k ih hk_odd hk1 S hcop ↦ ?_
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk1.ne'
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hp_odd : Odd p := hk_odd.of_dvd_nat hpk
  obtain ⟨r, m, hr, hk_eq, hpm⟩ := exists_prime_pow_mul_not_dvd hp k (by omega) hpk
  have hcop_pm : (p ^ r).Coprime m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left r
  have hm₁ : p ^ r ∣ k := ⟨m, hk_eq⟩
  have hm₂ : m ∣ k := ⟨p ^ r, by rw [hk_eq, mul_comm]⟩
  have hdiv_pr : p ∣ p ^ r := dvd_pow_self p (by omega)
  rw [isWeightedZeroSumSeq_unitSet_iff_of_coprime_mul hk_eq hcop_pm (hm₁ := hm₁) (hm₂ := hm₂)]
  refine ⟨?_, ?_⟩
  · refine isWeightedZeroSumSeq_unitSet_prime_pow hp hp_odd hr ?_
    rw [card_filter_fin_map (ZMod.castHom hm₁ (ZMod (p ^ r))) S (· ∈ unitSet (p ^ r))]
    have hfilt_eq :
        (Finset.univ.filter fun j : Fin S.length ↦
          ZMod.castHom hm₁ (ZMod (p ^ r)) S[j] ∈ unitSet (p ^ r)) =
        (Finset.univ.filter fun j : Fin S.length ↦
          ZMod.castHom (dvd_trans hdiv_pr hm₁) (ZMod p) S[j] ≠ 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_unitSet_prime_pow_iff hp hr (hdiv := hdiv_pr)]
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    rw [hfilt_eq]
    exact hcop p hp (dvd_trans hdiv_pr hm₁)
  · have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hk_eq ▸ (by omega : 0 < k))
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hm_pos.ne') with rfl | hm1
    · obtain ⟨i₀, -, -⟩ := Finset.one_lt_card.mp
        (lt_of_lt_of_le Nat.one_lt_two (hcop p hp hpk))
      have hSne : S ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i₀.isLt)
      exact AddCommMonoid.isWeightedZeroSumSeq_of_const_weight
        (by simpa using hSne) (one_mem_unitSet 1) (Subsingleton.elim _ _)
    · have hpr1 : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
      have hmk : m < k := by
        rw [hk_eq]
        exact lt_mul_of_one_lt_left hm_pos hpr1
      have hm_odd : Odd m := hk_odd.of_dvd_nat hm₂
      refine ih m hmk hm_odd hm1 ?_
      intro q hq hqm
      rw [card_filter_fin_map (ZMod.castHom hm₂ (ZMod m)) S
        (fun y ↦ ZMod.castHom hqm (ZMod q) y ≠ 0)]
      have hfilt_eq :
          (Finset.univ.filter fun j : Fin S.length ↦
            ZMod.castHom hqm (ZMod q) (ZMod.castHom hm₂ (ZMod m) S[j]) ≠ 0) =
          (Finset.univ.filter fun j : Fin S.length ↦
            ZMod.castHom (dvd_trans hqm hm₂) (ZMod q) S[j] ≠ 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
      rw [hfilt_eq]
      exact hcop q hq (dvd_trans hqm hm₂)

/-- Modular-divisibility wrapper for `ZMod.isWeightedZeroSumSeq_unitSet_of_forall_prime_dvd`: for
odd $n > 1$, if every prime divisor $p \mid n$ fails to divide at least two entries of $S$ in
$\mathbb{Z}/n\mathbb{Z}$, then $S$ is a $U(n)$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_unitSet_of_forall_prime_not_dvd {n : ℕ} (hn_odd : Odd n) (hn1 : 1 < n)
    {S : List (ZMod n)}
    (hcop : ∀ p : ℕ, p.Prime → p ∣ n →
      ∃ i j : Fin S.length, i ≠ j ∧ ¬ ((p : ZMod n) ∣ S[i]) ∧ ¬ ((p : ZMod n) ∣ S[j])) :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) S := by
  refine isWeightedZeroSumSeq_unitSet_of_forall_prime_dvd hn_odd hn1 fun p hp hpn ↦ ?_
  obtain ⟨i, j, hij, hi, hj⟩ := hcop p hp hpn
  rw [ZMod.natCast_dvd_iff_castHom_eq_zero hpn] at hi hj
  exact Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
    j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, hij⟩

/-- Any sequence $S$ in $\mathbb{Z}/n\mathbb{Z}$ ($n$ odd) with at least two entries in $U(n)$ is
a $U(n)$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_unitSet_of_two_units {n : ℕ} (hn_odd : Odd n) {S : List (ZMod n)}
    (hunits : 2 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i] ∈ unitSet n).card) :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSet n) S := by
  have hn_pos : 0 < n := by
    obtain ⟨k, rfl⟩ := hn_odd
    omega
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn_pos.ne') with rfl | hn1
  · obtain ⟨i₀, -, -⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two hunits)
    have hSne : S ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i₀.isLt)
    exact AddCommMonoid.isWeightedZeroSumSeq_of_const_weight hSne (one_mem_unitSet 1)
      (Subsingleton.elim _ _)
  · refine isWeightedZeroSumSeq_unitSet_of_forall_prime_dvd hn_odd hn1 fun p hp hpn ↦ ?_
    refine hunits.trans (Finset.card_le_card fun i hi ↦ ?_)
    have hmem : S[i] ∈ unitSet n := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      (mem_unitSet_iff_forall_prime_dvd hn_pos).mp hmem p hp hpn⟩

/-! ### 4. Parity sharpness -/

/-- Sharpness of oddness in `ZMod.unitSet_add_unitSet_prime_pow`: for every $r \ge 1$,
$U(2^r) + U(2^r) \ne \mathbb{Z}/2^r\mathbb{Z}$ since $1 \notin U(2^r) + U(2^r)$. -/
theorem not_unitSet_add_unitSet_two_pow_eq_univ {r : ℕ} (hr : 1 ≤ r) :
    unitSet (2 ^ r) + unitSet (2 ^ r) ≠ Set.univ := by
  intro heq
  have h1 : (1 : ZMod (2 ^ r)) ∈ unitSet (2 ^ r) + unitSet (2 ^ r) := by
    rw [heq]
    exact Set.mem_univ _
  obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.mp h1
  have hdiv : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
  let π := ZMod.castHom hdiv (ZMod 2)
  have hπu : π u ≠ 0 := (mem_unitSet_prime_pow_iff Nat.prime_two hr (hdiv := hdiv)).mp hu
  have hπv : π v ≠ 0 := (mem_unitSet_prime_pow_iff Nat.prime_two hr (hdiv := hdiv)).mp hv
  have hu1 : π u = 1 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (π u) with h | h
    · exact absurd h hπu
    · exact h
  have hv1 : π v = 1 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (π v) with h | h
    · exact absurd h hπv
    · exact h
  have hsum : π (u + v) = π 1 := congrArg π huv
  rw [map_add, hu1, hv1, map_one] at hsum
  exact absurd hsum (by decide)

/-- Sharpness of oddness in Griffiths' theorem: the triple $[1, 1, 1]$ of units in
$\mathbb{Z}/2\mathbb{Z}$ is not a $U(2)$-weighted zero-sum sequence. -/
theorem not_isWeightedZeroSumSeq_unitSet_two_triple :
    ¬ AddCommMonoid.IsWeightedZeroSumSeq (unitSet 2) ([1, 1, 1] : List (ZMod 2)) := by
  rw [AddCommMonoid.isWeightedZeroSumSeq_triple_iff]
  rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hsum⟩
  have h1 : ∀ a : ZMod 2, a ∈ unitSet 2 → a = 1 := by
    intro a ha
    have hne : a ≠ 0 := (mem_unitSet_prime_iff Nat.prime_two).mp ha
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl
    · exact absurd rfl hne
    · rfl
  rw [h1 a₁ ha₁, h1 a₂ ha₂, h1 a₃ ha₃] at hsum
  exact absurd hsum (by decide)

end ZMod
