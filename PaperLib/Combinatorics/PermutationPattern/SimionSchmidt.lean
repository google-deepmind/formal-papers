module

public import PaperLib.Combinatorics.PermutationPattern.BlockDecomp
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Simion–Schmidt and Mansour Enumerations of `(231, 321)`-Avoiding Subclasses

Block-avoidance characterizations and exact closed-form enumerations of classical subclasses of
`S_n(231, 321)` due to Simion–Schmidt and Mansour, proved bijectively from the cyclic-prefix block
decomposition `Equiv.Perm.avoids231And321DecompEquiv`:

- `|S_n(231, 321)| = 2 ^ (n - 1)` for `1 ≤ n`;
- `|S_n(231, 321, 132)| = n` for `1 ≤ n` (via an explicit bijection with `Fin n`);
- `|S_n(231, 321, 213)| = n` for `1 ≤ n`;
- `|S_n(231, 321, 312)| = Nat.fib (n + 1)` for all `n : ℕ`;
- `|S_n(231, 321, 2143)| = n.choose 2 + 1` for all `n : ℕ`.

## Main declarations

- `Equiv.Perm.avoidsPattern_directSum_perm132_headLastPerm_iff`,
  `Equiv.Perm.avoidsPattern_directSum_perm213_headLastPerm_iff`,
  `Equiv.Perm.avoidsPattern_directSum_perm312_iff`,
  `Equiv.Perm.avoidsPattern_directSum_perm2143_headLastPerm_iff`: exact block-avoidance criteria
  for `headLastPerm k ⊕ τ` and general direct sums.
- `Equiv.Perm.card_avoids_perm231_perm321`: `|S_n(231, 321)| = 2 ^ (n - 1)` for `1 ≤ n`.
- `Equiv.Perm.avoids231And321And132EquivFin`,
  `Equiv.Perm.card_avoids_perm231_perm321_perm132`: explicit bijection with `Fin n` and
  enumeration `|S_n(231, 321, 132)| = n` for `1 ≤ n`.
- `Equiv.Perm.card_avoids_perm231_perm321_perm213`: `|S_n(231, 321, 213)| = n` for `1 ≤ n`.
- `Equiv.Perm.card_avoids_perm231_perm321_perm312`: `|S_n(231, 321, 312)| = Nat.fib (n + 1)`.
- `Equiv.Perm.card_avoids_perm231_perm321_perm2143`:
  `|S_n(231, 321, 2143)| = n.choose 2 + 1`.
- `Equiv.Perm.simionSchmidt_classical_fin4_witnesses`: concrete `Fin 4` `by decide` checks for
  all five classical avoidance classes.

## References

* Yujie Du, Philip B. Zhang, *Enumerations of some pattern-avoiding Fishburn permutations*,
  arXiv:2302.13767 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm

section BlockAvoidanceCriteria

private lemma exists_inversion_of_ne_one {n : ℕ} {τ : Perm (Fin n)} (h : τ ≠ 1) :
    ∃ a b : Fin n, a < b ∧ τ b < τ a := by
  by_contra hnone
  push Not at hnone
  have hsm : StrictMono τ := fun a b hab ↦
    lt_of_le_of_ne (hnone a b hab) fun heq ↦ hab.ne (τ.injective heq)
  exact h (by ext i; exact congrArg Fin.val (congrFun hsm.eq_id i))

private lemma same_block_of_lt {m n : ℕ} {σ : Perm (Fin m)} {τ : Perm (Fin n)}
    {x y : Fin (m + n)} (hxy : x < y) (hval : directSum σ τ y < directSum σ τ x) :
    (x.val < m ∧ y.val < m) ∨ (m ≤ x.val ∧ m ≤ y.val) := by
  by_cases hx : x.val < m <;> by_cases hy : y.val < m
  · exact Or.inl ⟨hx, hy⟩
  · exfalso
    have hvx : (directSum σ τ x).val < m := (directSum_lt_left_iff σ τ x).mpr hx
    have hvy : ¬ (directSum σ τ y).val < m := (directSum_lt_left_iff σ τ y).not.mpr hy
    have hlt : (directSum σ τ y).val < (directSum σ τ x).val := hval
    omega
  · have hlt : x.val < y.val := hxy; omega
  · exact Or.inr ⟨by omega, by omega⟩

private lemma split_triple_left {m n : ℕ}
    {a b c : Fin (m + n)} (hab : a < b) (hbc : b < c) (ha : a.val < m) (hc : c.val < m) :
    ∃ a' b' c' : Fin m,
      a = Fin.castAdd n a' ∧ b = Fin.castAdd n b' ∧ c = Fin.castAdd n c' ∧
        a' < b' ∧ b' < c' := by
  have h1 : a.val < b.val := hab
  have h2 : b.val < c.val := hbc
  exact ⟨⟨a.val, ha⟩, ⟨b.val, by omega⟩, ⟨c.val, hc⟩, Fin.ext rfl, Fin.ext rfl, Fin.ext rfl,
    hab, hbc⟩

private lemma split_triple_right {m n : ℕ}
    {a b c : Fin (m + n)} (hab : a < b) (hbc : b < c) (ha : m ≤ a.val) (hc : m ≤ c.val) :
    ∃ a' b' c' : Fin n,
      a = Fin.natAdd m a' ∧ b = Fin.natAdd m b' ∧ c = Fin.natAdd m c' ∧
        a' < b' ∧ b' < c' := by
  have h1 : a.val < b.val := hab
  have h2 : b.val < c.val := hbc
  have halt : a.val < m + n := a.isLt
  have hblt : b.val < m + n := b.isLt
  have hclt : c.val < m + n := c.isLt
  exact ⟨⟨a.val - m, by omega⟩, ⟨b.val - m, by omega⟩, ⟨c.val - m, by omega⟩,
    Fin.ext (by simp; omega), Fin.ext (by simp; omega), Fin.ext (by simp; omega),
    Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩

private lemma split_pair_left {m n : ℕ}
    {a b : Fin (m + n)} (hab : a < b) (hb : b.val < m) :
    ∃ a' b' : Fin m, a = Fin.castAdd n a' ∧ b = Fin.castAdd n b' ∧ a' < b' := by
  have h1 : a.val < b.val := hab
  exact ⟨⟨a.val, by omega⟩, ⟨b.val, hb⟩, Fin.ext rfl, Fin.ext rfl, hab⟩

private lemma split_pair_right {m n : ℕ}
    {a b : Fin (m + n)} (hab : a < b) (ha : m ≤ a.val) :
    ∃ a' b' : Fin n, a = Fin.natAdd m a' ∧ b = Fin.natAdd m b' ∧ a' < b' := by
  have h1 : a.val < b.val := hab
  have halt : a.val < m + n := a.isLt
  have hblt : b.val < m + n := b.isLt
  exact ⟨⟨a.val - m, by omega⟩, ⟨b.val - m, by omega⟩,
    Fin.ext (by simp; omega), Fin.ext (by simp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩

/-- A direct sum `headLastPerm k ⊕ τ` avoids `132` iff `τ = 1`. -/
theorem avoidsPattern_directSum_perm132_headLastPerm_iff {k m : ℕ} (τ : Perm (Fin m)) :
    (directSum (headLastPerm k) τ).AvoidsPattern PatternPerm.perm132 ↔ τ = 1 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨a, b, hab, hba⟩ := exists_inversion_of_ne_one hne
    refine (avoidsPattern_perm132_iff _).mp h (Fin.castAdd m 0)
      (Fin.natAdd (k + 1) a) (Fin.natAdd (k + 1) b) ?_
      ((Fin.natAdd_lt_natAdd_iff (k + 1)).mpr hab)
      ⟨directSum_castAdd_lt_natAdd _ _ 0 b, (directSum_natAdd_lt_natAdd_iff _ _ b a).mpr hba⟩
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  · rintro rfl
    rw [avoidsPattern_perm132_iff]
    intro p q r hpq hqr ⟨hpr, hrq⟩
    rcases same_block_of_lt hqr hrq with ⟨_, hrl⟩ | ⟨hql, _⟩
    · obtain ⟨p', q', r', rfl, rfl, rfl, hpq', hqr'⟩ :=
        split_triple_left hpq hqr
          (by have : p.val < q.val := hpq; have : q.val < r.val := hqr; omega) hrl
      rw [directSum_castAdd_lt_castAdd_iff] at hpr hrq
      exact (avoidsPattern_perm132_iff (headLastPerm k)).mp
        (headLastPerm_avoidsPattern_perm132 k) p' q' r' hpq' hqr' ⟨hpr, hrq⟩
    · obtain ⟨q', r', rfl, rfl, hqr'⟩ := split_pair_right hqr hql
      rw [directSum_natAdd_lt_natAdd_iff] at hrq
      exact lt_asymm hqr' hrq

/-- A direct sum `headLastPerm k ⊕ τ` (`τ : Perm (Fin m)`) avoids `213` iff either `k = 0` and `τ`
avoids `213`, or `m = 0`. -/
theorem avoidsPattern_directSum_perm213_headLastPerm_iff {k m : ℕ} (τ : Perm (Fin m)) :
    (directSum (headLastPerm k) τ).AvoidsPattern PatternPerm.perm213 ↔
      (k = 0 ∧ τ.AvoidsPattern PatternPerm.perm213) ∨ m = 0 := by
  constructor
  · intro h
    by_cases hm0 : m = 0
    · exact Or.inr hm0
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      by_cases hk0 : k = 0
      · left; refine ⟨hk0, ?_⟩
        rw [avoidsPattern_perm213_iff]
        intro a b c hab hbc ⟨hba, hac⟩
        exact (avoidsPattern_perm213_iff _).mp h (Fin.natAdd (k + 1) a) (Fin.natAdd (k + 1) b)
          (Fin.natAdd (k + 1) c) ((Fin.natAdd_lt_natAdd_iff _).mpr hab)
          ((Fin.natAdd_lt_natAdd_iff _).mpr hbc)
          ⟨(directSum_natAdd_lt_natAdd_iff _ _ b a).mpr hba,
            (directSum_natAdd_lt_natAdd_iff _ _ a c).mpr hac⟩
      · exfalso
        have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
        refine (avoidsPattern_perm213_iff _).mp h (Fin.castAdd m 0)
          (Fin.castAdd m ⟨1, by omega⟩) (Fin.natAdd (k + 1) ⟨0, hm_pos⟩)
          ((Fin.strictMono_castAdd m).lt_iff_lt.mpr (Fin.lt_def.mpr Nat.zero_lt_one)) ?_
          ⟨?_, directSum_castAdd_lt_natAdd _ _ 0 ⟨0, hm_pos⟩⟩
        · rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; dsimp; omega
        · rw [directSum_castAdd_lt_castAdd_iff, Fin.lt_def, headLastPerm_zero, Fin.val_last,
            val_headLastPerm_of_pos (by dsimp; omega)]; dsimp; omega
  · rintro (⟨rfl, hτ⟩ | rfl)
    · rw [avoidsPattern_perm213_iff]
      intro p q r hpq hqr ⟨hqp, hpr⟩
      rcases same_block_of_lt hpq hqp with ⟨_, hql⟩ | ⟨hpl, _⟩
      · have hp_lt : p.val < q.val := hpq; omega
      · obtain ⟨p', q', r', rfl, rfl, rfl, hpq', hqr'⟩ :=
          split_triple_right hpq hqr hpl (le_trans hpl (le_of_lt (hpq.trans hqr)))
        rw [directSum_natAdd_lt_natAdd_iff] at hqp hpr
        exact (avoidsPattern_perm213_iff τ).mp hτ p' q' r' hpq' hqr' ⟨hqp, hpr⟩
    · rw [avoidsPattern_perm213_iff]
      intro p q r hpq hqr ⟨hqp, hpr⟩
      obtain ⟨p', q', r', rfl, rfl, rfl, hpq', hqr'⟩ :=
        split_triple_left hpq hqr (by have := p.isLt; omega) (by have := r.isLt; omega)
      rw [directSum_castAdd_lt_castAdd_iff] at hqp hpr
      exact (avoidsPattern_perm213_iff (headLastPerm k)).mp
        (headLastPerm_avoidsPattern_perm213 k) p' q' r' hpq' hqr' ⟨hqp, hpr⟩

/-- Direct sum preserves and reflects `312`-avoidance. -/
theorem avoidsPattern_directSum_perm312_iff {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    (directSum σ τ).AvoidsPattern PatternPerm.perm312 ↔
      σ.AvoidsPattern PatternPerm.perm312 ∧ τ.AvoidsPattern PatternPerm.perm312 := by
  rw [avoidsPattern_perm312_iff, avoidsPattern_perm312_iff, avoidsPattern_perm312_iff]
  constructor
  · intro h
    refine ⟨fun i k j hik hkj ⟨hkj', hji⟩ ↦ ?_, fun i k j hik hkj ⟨hkj', hji⟩ ↦ ?_⟩
    · exact h (Fin.castAdd n i) (Fin.castAdd n k) (Fin.castAdd n j)
        ((Fin.strictMono_castAdd n).lt_iff_lt.mpr hik)
        ((Fin.strictMono_castAdd n).lt_iff_lt.mpr hkj)
        ⟨(directSum_castAdd_lt_castAdd_iff σ τ k j).mpr hkj',
          (directSum_castAdd_lt_castAdd_iff σ τ j i).mpr hji⟩
    · exact h (Fin.natAdd m i) (Fin.natAdd m k) (Fin.natAdd m j)
        ((Fin.natAdd_lt_natAdd_iff m).mpr hik) ((Fin.natAdd_lt_natAdd_iff m).mpr hkj)
        ⟨(directSum_natAdd_lt_natAdd_iff σ τ k j).mpr hkj',
          (directSum_natAdd_lt_natAdd_iff σ τ j i).mpr hji⟩
  · rintro ⟨hσ, hτ⟩ i k j hik hkj ⟨hkj', hji⟩
    rcases same_block_of_lt (hik.trans hkj) hji with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · obtain ⟨i', k', j', rfl, rfl, rfl, hik', hkj''⟩ := split_triple_left hik hkj hi hj
      rw [directSum_castAdd_lt_castAdd_iff] at hkj' hji
      exact hσ i' k' j' hik' hkj'' ⟨hkj', hji⟩
    · obtain ⟨i', k', j', rfl, rfl, rfl, hik', hkj''⟩ := split_triple_right hik hkj hi hj
      rw [directSum_natAdd_lt_natAdd_iff] at hkj' hji
      exact hτ i' k' j' hik' hkj'' ⟨hkj', hji⟩

/-- A direct sum `headLastPerm k ⊕ τ` avoids `2143` iff either `k = 0` and `τ` avoids `2143`, or
`1 ≤ k` and `τ = 1`. -/
theorem avoidsPattern_directSum_perm2143_headLastPerm_iff {k m : ℕ} (τ : Perm (Fin m)) :
    (directSum (headLastPerm k) τ).AvoidsPattern PatternPerm.perm2143 ↔
      (k = 0 ∧ τ.AvoidsPattern PatternPerm.perm2143) ∨ (1 ≤ k ∧ τ = 1) := by
  constructor
  · intro h
    by_cases hk0 : k = 0
    · left; refine ⟨hk0, ?_⟩
      rw [avoidsPattern_perm2143_iff]
      intro a b c d hab hbc hcd ⟨hba, had, hdc⟩
      exact (avoidsPattern_perm2143_iff _).mp h (Fin.natAdd (k + 1) a) (Fin.natAdd (k + 1) b)
        (Fin.natAdd (k + 1) c) (Fin.natAdd (k + 1) d)
        ((Fin.natAdd_lt_natAdd_iff _).mpr hab) ((Fin.natAdd_lt_natAdd_iff _).mpr hbc)
        ((Fin.natAdd_lt_natAdd_iff _).mpr hcd)
        ⟨(directSum_natAdd_lt_natAdd_iff _ _ b a).mpr hba,
          (directSum_natAdd_lt_natAdd_iff _ _ a d).mpr had,
          (directSum_natAdd_lt_natAdd_iff _ _ d c).mpr hdc⟩
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      right; refine ⟨hk1, ?_⟩
      by_contra hne
      obtain ⟨a, b, hab, hba⟩ := exists_inversion_of_ne_one hne
      refine (avoidsPattern_perm2143_iff _).mp h (Fin.castAdd m 0)
        (Fin.castAdd m ⟨1, by omega⟩) (Fin.natAdd (k + 1) a) (Fin.natAdd (k + 1) b)
        ((Fin.strictMono_castAdd m).lt_iff_lt.mpr (Fin.lt_def.mpr Nat.zero_lt_one))
        (Fin.lt_def.mpr (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
        ((Fin.natAdd_lt_natAdd_iff (k + 1)).mpr hab)
        ⟨?_, directSum_castAdd_lt_natAdd _ _ 0 b,
          (directSum_natAdd_lt_natAdd_iff _ _ b a).mpr hba⟩
      rw [directSum_castAdd_lt_castAdd_iff, Fin.lt_def, headLastPerm_zero, Fin.val_last,
        val_headLastPerm_of_pos (by dsimp; omega)]; dsimp; omega
  · rintro (⟨rfl, hτ⟩ | ⟨hk1, rfl⟩)
    · rw [avoidsPattern_perm2143_iff]
      intro p q r s hpq hqr hrs ⟨hqp, hps, hsr⟩
      rcases same_block_of_lt hpq hqp with ⟨_, hql⟩ | ⟨hpl, _⟩
      · have hp_lt : p.val < q.val := hpq; omega
      · have hqr_lt : q.val < r.val := hqr
        obtain ⟨p', q', rfl, rfl, hpq'⟩ := split_pair_right hpq hpl
        have hpr_le : 1 ≤ r.val := le_trans hpl (le_of_lt (hpq.trans hqr))
        obtain ⟨r', s', rfl, rfl, hrs'⟩ := split_pair_right hrs hpr_le
        have hqr' : q' < r' := Fin.lt_def.mpr (by simpa [Fin.val_natAdd] using hqr_lt)
        rw [directSum_natAdd_lt_natAdd_iff] at hqp hps hsr
        exact (avoidsPattern_perm2143_iff τ).mp hτ p' q' r' s' hpq' hqr' hrs' ⟨hqp, hps, hsr⟩
    · rw [avoidsPattern_perm2143_iff]
      intro p q r s hpq hqr hrs ⟨hqp, hps, hsr⟩
      rcases same_block_of_lt hrs hsr with ⟨_, hsl⟩ | ⟨hrl, _⟩
      · have hqr_lt : q.val < r.val := hqr
        have hrs_lt : r.val < s.val := hrs
        obtain ⟨p', q', rfl, rfl, hpq'⟩ := split_pair_left hpq (by omega)
        obtain ⟨r', s', rfl, rfl, hrs'⟩ := split_pair_left hrs hsl
        have hqr' : q' < r' := Fin.lt_def.mpr (by simpa [Fin.val_castAdd] using hqr_lt)
        rw [directSum_castAdd_lt_castAdd_iff] at hqp hps hsr
        exact (avoidsPattern_perm2143_iff (headLastPerm k)).mp
          (headLastPerm_avoidsPattern_perm2143 k) p' q' r' s' hpq' hqr' hrs' ⟨hqp, hps, hsr⟩
      · obtain ⟨r', s', rfl, rfl, hrs'⟩ := split_pair_right hrs hrl
        rw [directSum_natAdd_lt_natAdd_iff] at hsr
        exact lt_asymm hrs' hsr

end BlockAvoidanceCriteria

section Enumerations

/-- **Simion–Schmidt power-of-two enumeration**: for `1 ≤ n`, the number of `(231, 321)`-avoiding
permutations of `Fin n` is `2 ^ (n - 1)`. -/
theorem card_avoids_perm231_perm321 {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321).card =
      2 ^ (n - 1) := by
  let a : ℕ → ℕ := fun m ↦ (Finset.univ.filter fun ω : Perm (Fin m) ↦
    ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321).card
  have ha0 : a 0 = 1 := by decide
  have ha_rec : ∀ m : ℕ, 0 < m → a m = ∑ j ∈ Finset.range m, a j := fun m hm ↦ by
    have hcongr := Fintype.card_congr (avoids231And321DecompEquiv m hm)
    simp only [Fintype.card_subtype, Fintype.card_sigma] at hcongr
    have hrev : (∑ k : Fin m, a (m - 1 - k.val)) = ∑ k : Fin m, a (Fin.revPerm k).val :=
      Finset.sum_congr rfl fun k _ ↦ congrArg a (by simp [Fin.revPerm_apply, Fin.val_rev]; omega)
    change a m = ∑ k : Fin m, a (m - 1 - k.val) at hcongr
    rw [hcongr, hrev, Equiv.sum_comp Fin.revPerm (fun j : Fin m ↦ a j.val)]
    exact Fin.sum_univ_eq_sum_range a m
  have ha_pow : ∀ k : ℕ, a (k + 1) = 2 ^ k := by
    intro k
    induction k with
    | zero => rw [ha_rec 1 (by decide), Finset.sum_range_one, ha0, pow_zero]
    | succ k ih =>
      have h1 := ha_rec (k + 2) (by omega)
      have h2 := ha_rec (k + 1) (by omega)
      rw [Finset.sum_range_succ, ← h2] at h1
      rw [h1, ih, pow_succ', two_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using ha_pow k

/-- Canonical bijection between `S_n(231, 321, 132)` and `Fin n` for `0 < n`. -/
@[expose] def avoids231And321And132EquivFin (n : ℕ) (hn : 0 < n) :
    {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm231 ∧
        ω.AvoidsPattern PatternPerm.perm321 ∧ ω.AvoidsPattern PatternPerm.perm132} ≃
      Fin n where
  toFun ω := ω.val ⟨0, hn⟩
  invFun k :=
    have hkn : k.val + 1 + (n - 1 - k.val) = n := by have := k.isLt; omega
    ⟨castPerm hkn (directSum (headLastPerm k.val) 1), by
      rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
        avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff,
        avoidsPattern_directSum_perm132_headLastPerm_iff]
      exact ⟨⟨headLastPerm_avoidsPattern_perm231 k.val, one_avoidsPattern_perm231 _⟩,
        ⟨headLastPerm_avoidsPattern_perm321 k.val, one_avoidsPattern_perm321 _⟩, rfl⟩⟩
  left_inv ω := Subtype.ext <| by
    have hdecomp := decomp_eq_of_avoids hn ω.property.1 ω.property.2.1
    have h132 := ω.property.2.2
    rw [← hdecomp, avoidsPattern_castPerm_iff,
      avoidsPattern_directSum_perm132_headLastPerm_iff] at h132
    refine (eq_castPerm_of_castPerm_eq (n := n) rfl rfl _ _ _ _ ?_).trans hdecomp
    exact (castPerm_refl rfl 1).trans h132.symm
  right_inv k := Fin.ext (head_castPerm_directSum_headLastPerm hn _ 1)

@[simp, grind =] theorem avoids231And321And132EquivFin_apply (n : ℕ) (hn : 0 < n)
    (ω : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm231 ∧
      ω.AvoidsPattern PatternPerm.perm321 ∧ ω.AvoidsPattern PatternPerm.perm132}) :
    avoids231And321And132EquivFin n hn ω = ω.val ⟨0, hn⟩ := rfl

@[simp, grind =] theorem coe_avoids231And321And132EquivFin_symm (n : ℕ) (hn : 0 < n) (k : Fin n) :
    ((avoids231And321And132EquivFin n hn).symm k : Perm (Fin n)) =
      castPerm (by have := k.isLt; omega : k.val + 1 + (n - 1 - k.val) = n)
        (directSum (headLastPerm k.val) 1) := rfl

/-- **Simion–Schmidt enumeration of `S_n(231, 321, 132)`**: for `1 ≤ n`, there are exactly `n`
permutations in `S_n` avoiding `231`, `321`, and `132`. -/
theorem card_avoids_perm231_perm321_perm132 {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm132).card = n := by
  simpa only [Fintype.card_subtype, Fintype.card_fin] using
    Fintype.card_congr (avoids231And321And132EquivFin n hn)

private def avoids231And321And213DecompEquiv (m : ℕ) :
    {ω : Perm (Fin (m + 2)) // ω.AvoidsPattern PatternPerm.perm231 ∧
        ω.AvoidsPattern PatternPerm.perm321 ∧ ω.AvoidsPattern PatternPerm.perm213} ≃
      {τ : Perm (Fin (m + 1)) // τ.AvoidsPattern PatternPerm.perm231 ∧
        τ.AvoidsPattern PatternPerm.perm321 ∧ τ.AvoidsPattern PatternPerm.perm213} ⊕ Unit where
  toFun ω :=
    if h0 : (ω.val ⟨0, by omega⟩).val = 0 then
      let p := avoids231And321DecompEquiv (m + 2) (by omega) ⟨ω.val, ω.property.1, ω.property.2.1⟩
      have hp1 : p.1.val = 0 := (congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).trans h0
      Sum.inl ⟨castPerm (by omega : m + 2 - 1 - p.1.val = m + 1) p.2.val, by
        have hdecomp := decomp_eq_of_avoids (by omega) ω.property.1 ω.property.2.1
        have h213 := ω.property.2.2
        rw [← hdecomp, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm213_headLastPerm_iff] at h213
        have hmne : m + 2 - 1 - p.1.val ≠ 0 := by omega
        rcases h213 with ⟨_, hτ213⟩ | hzero
        · rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff]
          exact ⟨p.2.property.1, p.2.property.2, hτ213⟩
        · exact absurd hzero hmne⟩
    else Sum.inr ()
  invFun
    | Sum.inl τ =>
      ⟨castPerm (by omega : 0 + 1 + (m + 1) = m + 2) (directSum (headLastPerm 0) τ.val), by
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff,
          avoidsPattern_directSum_perm213_headLastPerm_iff]
        exact ⟨⟨headLastPerm_avoidsPattern_perm231 0, τ.property.1⟩,
          ⟨headLastPerm_avoidsPattern_perm321 0, τ.property.2.1⟩, Or.inl ⟨rfl, τ.property.2.2⟩⟩⟩
    | Sum.inr () =>
      ⟨castPerm (by omega : (m + 1) + 1 + 0 = m + 2)
          (directSum (headLastPerm (m + 1)) (1 : Perm (Fin 0))), by
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff,
          avoidsPattern_directSum_perm213_headLastPerm_iff]
        exact ⟨⟨headLastPerm_avoidsPattern_perm231 _, one_avoidsPattern_perm231 _⟩,
          ⟨headLastPerm_avoidsPattern_perm321 _, one_avoidsPattern_perm321 _⟩, Or.inr rfl⟩⟩
  left_inv ω := by
    have hdecomp := decomp_eq_of_avoids (by omega) ω.property.1 ω.property.2.1
    set p := avoids231And321DecompEquiv (m + 2) (by omega) ⟨ω.val, ω.property.1, ω.property.2.1⟩
    dsimp only
    split_ifs with h0
    · have hp1 : p.1.val = 0 := (congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).trans h0
      refine Subtype.ext <| (eq_castPerm_of_castPerm_eq (n := m + 2) hp1.symm
        (by omega : m + 2 - 1 - 0 = m + 2 - 1 - p.1.val)
        (by omega) (by omega) _ _ ?_).trans hdecomp
      rw [castPerm_castPerm, castPerm_refl]
    · apply Subtype.ext
      have h213 := ω.property.2.2
      rw [← hdecomp, avoidsPattern_castPerm_iff,
        avoidsPattern_directSum_perm213_headLastPerm_iff] at h213
      have hq_val : p.1.val = m + 1 := by
        rcases h213 with ⟨hkz, _⟩ | hm0
        · rw [fst_avoids231And321DecompEquiv] at hkz; exact absurd hkz h0
        · rw [fst_avoids231And321DecompEquiv] at hm0
          have hp_eq : p.1 = ω.val ⟨0, by omega⟩ := fst_avoids231And321DecompEquiv _ _ _
          have := (ω.val ⟨0, by omega⟩).isLt
          rw [hp_eq]; dsimp only at hm0 ⊢; omega
      refine (eq_castPerm_of_castPerm_eq hq_val.symm
        (by omega : 0 = m + 2 - 1 - p.1.val) (by omega) (by omega) _ _ ?_).trans hdecomp
      ext x; have := x.isLt; exfalso; omega
  right_inv
    | Sum.inl τ => by
      let ω := castPerm (by omega : 0 + 1 + (m + 1) = m + 2) (directSum (headLastPerm 0) τ.val)
      have h0 : (ω ⟨0, by omega⟩).val = 0 := head_castPerm_directSum_headLastPerm _ _ _
      dsimp only; rw [dite_eq_left h0]; congr 1; apply Subtype.ext
      have hω_av : ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 := by
        dsimp [ω]
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff]
        exact ⟨⟨headLastPerm_avoidsPattern_perm231 0, τ.property.1⟩,
          ⟨headLastPerm_avoidsPattern_perm321 0, τ.property.2.1⟩⟩
      have hdecomp := decomp_eq_of_avoids (by omega) hω_av.1 hω_av.2
      have hp1 :
          (avoids231And321DecompEquiv (m + 2) (by omega) ⟨ω, hω_av.1, hω_av.2⟩).1.val = 0 :=
        (congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).trans h0
      exact castPerm_eq_of_directSum_headLastPerm hp1 (by omega) _ _ _ _ hdecomp
    | Sum.inr () => by
      have h0 : (castPerm (by omega : (m + 1) + 1 + 0 = m + 2)
          (directSum (headLastPerm (m + 1)) (1 : Perm (Fin 0))) ⟨0, by omega⟩).val ≠ 0 := by
        rw [head_castPerm_directSum_headLastPerm]; omega
      dsimp only; rw [dite_eq_right h0]

/-- **Simion–Schmidt enumeration of `S_n(231, 321, 213)`**: for `1 ≤ n`, there are exactly `n`
permutations in `S_n` avoiding `231`, `321`, and `213`. -/
theorem card_avoids_perm231_perm321_perm213 {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm213).card = n := by
  let c : ℕ → ℕ := fun m ↦ (Finset.univ.filter fun ω : Perm (Fin m) ↦
    ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
      ω.AvoidsPattern PatternPerm.perm213).card
  have hrec : ∀ m : ℕ, c (m + 2) = c (m + 1) + 1 := fun m ↦ by
    simpa only [Fintype.card_subtype, Fintype.card_sum, Fintype.card_unit] using
      Fintype.card_congr (avoids231And321And213DecompEquiv m)
  have hc : ∀ k : ℕ, c (k + 1) = k + 1 := fun k ↦ by
    induction k with
    | zero => decide
    | succ k ih => rw [hrec k, ih]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hc k

private def avoids231And321And312DecompEquiv (m : ℕ) :
    {ω : Perm (Fin (m + 2)) // ω.AvoidsPattern PatternPerm.perm231 ∧
        ω.AvoidsPattern PatternPerm.perm321 ∧ ω.AvoidsPattern PatternPerm.perm312} ≃
      {τ : Perm (Fin (m + 1)) // τ.AvoidsPattern PatternPerm.perm231 ∧
        τ.AvoidsPattern PatternPerm.perm321 ∧ τ.AvoidsPattern PatternPerm.perm312} ⊕
      {τ : Perm (Fin m) // τ.AvoidsPattern PatternPerm.perm231 ∧
        τ.AvoidsPattern PatternPerm.perm321 ∧ τ.AvoidsPattern PatternPerm.perm312} where
  toFun ω :=
    let p := avoids231And321DecompEquiv (m + 2) (by omega) ⟨ω.val, ω.property.1, ω.property.2.1⟩
    have hdecomp := decomp_eq_of_avoids (by omega) ω.property.1 ω.property.2.1
    if h0 : (ω.val ⟨0, by omega⟩).val = 0 then
      have hp1 : p.1.val = 0 := (congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).trans h0
      Sum.inl ⟨castPerm (by omega : m + 2 - 1 - p.1.val = m + 1) p.2.val, by
        have h312 := ω.property.2.2
        rw [← hdecomp, avoidsPattern_castPerm_iff, avoidsPattern_directSum_perm312_iff] at h312
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff]
        exact ⟨p.2.property.1, p.2.property.2, h312.2⟩⟩
    else
      have hp1 : p.1.val = 1 := by
        have h312 := ω.property.2.2
        rw [← hdecomp, avoidsPattern_castPerm_iff, avoidsPattern_directSum_perm312_iff,
          headLastPerm_avoidsPattern_perm312_iff] at h312
        have hle : p.1.val ≤ 1 := h312.1
        have hne0 : p.1.val ≠ 0 := fun hz ↦
          h0 ((congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).symm.trans hz)
        omega
      Sum.inr ⟨castPerm (by omega : m + 2 - 1 - p.1.val = m) p.2.val, by
        have h312 := ω.property.2.2
        rw [← hdecomp, avoidsPattern_castPerm_iff, avoidsPattern_directSum_perm312_iff] at h312
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff]
        exact ⟨p.2.property.1, p.2.property.2, h312.2⟩⟩
  invFun
    | Sum.inl τ =>
      ⟨castPerm (by omega : 0 + 1 + (m + 1) = m + 2) (directSum (headLastPerm 0) τ.val), by
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff,
          avoidsPattern_directSum_perm312_iff, headLastPerm_avoidsPattern_perm312_iff]
        exact ⟨⟨headLastPerm_avoidsPattern_perm231 0, τ.property.1⟩,
          ⟨headLastPerm_avoidsPattern_perm321 0, τ.property.2.1⟩, ⟨by decide, τ.property.2.2⟩⟩⟩
    | Sum.inr τ =>
      ⟨castPerm (by omega : 1 + 1 + m = m + 2) (directSum (headLastPerm 1) τ.val), by
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff,
          avoidsPattern_directSum_perm312_iff, headLastPerm_avoidsPattern_perm312_iff]
        exact ⟨⟨headLastPerm_avoidsPattern_perm231 1, τ.property.1⟩,
          ⟨headLastPerm_avoidsPattern_perm321 1, τ.property.2.1⟩, ⟨by decide, τ.property.2.2⟩⟩⟩
  left_inv ω := by
    have hdecomp := decomp_eq_of_avoids (by omega) ω.property.1 ω.property.2.1
    set p := avoids231And321DecompEquiv (m + 2) (by omega) ⟨ω.val, ω.property.1, ω.property.2.1⟩
    dsimp only
    split_ifs with h0
    · have hp1 : p.1.val = 0 := (congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).trans h0
      refine Subtype.ext <| (eq_castPerm_of_castPerm_eq (n := m + 2) hp1.symm
        (by omega : m + 2 - 1 - 0 = m + 2 - 1 - p.1.val)
        (by omega) (by omega) _ _ ?_).trans hdecomp
      rw [castPerm_castPerm, castPerm_refl]
    · apply Subtype.ext
      have h312 := ω.property.2.2
      rw [← hdecomp, avoidsPattern_castPerm_iff, avoidsPattern_directSum_perm312_iff,
        headLastPerm_avoidsPattern_perm312_iff] at h312
      have hne0 : p.1.val ≠ 0 := fun hz ↦
        h0 ((congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).symm.trans hz)
      have hk1 : p.1.val = 1 := by have hle : p.1.val ≤ 1 := h312.1; omega
      refine (eq_castPerm_of_castPerm_eq (n := m + 2) hk1.symm
        (by omega : m = m + 2 - 1 - p.1.val) (by omega) (by omega) _ _ ?_).trans hdecomp
      rw [castPerm_castPerm, castPerm_refl]
  right_inv
    | Sum.inl τ => by
      let ω := castPerm (by omega : 0 + 1 + (m + 1) = m + 2) (directSum (headLastPerm 0) τ.val)
      have h0 : (ω ⟨0, by omega⟩).val = 0 := head_castPerm_directSum_headLastPerm _ _ _
      dsimp only; rw [dite_eq_left h0]; congr 1; apply Subtype.ext
      have hω_av : ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 := by
        dsimp [ω]
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff]
        exact ⟨⟨headLastPerm_avoidsPattern_perm231 0, τ.property.1⟩,
          ⟨headLastPerm_avoidsPattern_perm321 0, τ.property.2.1⟩⟩
      have hdecomp := decomp_eq_of_avoids (by omega) hω_av.1 hω_av.2
      have hp1 :
          (avoids231And321DecompEquiv (m + 2) (by omega) ⟨ω, hω_av.1, hω_av.2⟩).1.val = 0 :=
        (congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).trans h0
      exact castPerm_eq_of_directSum_headLastPerm hp1 (by omega) _ _ _ _ hdecomp
    | Sum.inr τ => by
      let ω := castPerm (by omega : 1 + 1 + m = m + 2) (directSum (headLastPerm 1) τ.val)
      have h0 : (ω ⟨0, by omega⟩).val = 1 := head_castPerm_directSum_headLastPerm _ _ _
      have hne : (ω ⟨0, by omega⟩).val ≠ 0 := by rw [h0]; omega
      dsimp only; rw [dite_eq_right hne]; congr 1; apply Subtype.ext
      have hω_av : ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 := by
        dsimp [ω]
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff]
        exact ⟨⟨headLastPerm_avoidsPattern_perm231 1, τ.property.1⟩,
          ⟨headLastPerm_avoidsPattern_perm321 1, τ.property.2.1⟩⟩
      have hdecomp := decomp_eq_of_avoids (by omega) hω_av.1 hω_av.2
      have hp1 :
          (avoids231And321DecompEquiv (m + 2) (by omega) ⟨ω, hω_av.1, hω_av.2⟩).1.val = 1 :=
        (congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).trans h0
      exact castPerm_eq_of_directSum_headLastPerm hp1 (by omega) _ _ _ _ hdecomp

/-- **Simion–Schmidt Fibonacci enumeration of `S_n(231, 321, 312)`**: for all `n : ℕ`, the number
of `(231, 321, 312)`-avoiding permutations of `Fin n` equals `Nat.fib (n + 1)`
(`1, 1, 2, 3, 5, 8, ...`). -/
theorem card_avoids_perm231_perm321_perm312 (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm312).card = Nat.fib (n + 1) := by
  let d : ℕ → ℕ := fun m ↦ (Finset.univ.filter fun ω : Perm (Fin m) ↦
    ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
      ω.AvoidsPattern PatternPerm.perm312).card
  have hd0 : d 0 = Nat.fib 1 := by decide
  have hd1 : d 1 = Nat.fib 2 := by decide
  have hrec : ∀ m : ℕ, d (m + 2) = d (m + 1) + d m := fun m ↦ by
    simpa only [Fintype.card_subtype, Fintype.card_sum] using
      Fintype.card_congr (avoids231And321And312DecompEquiv m)
  change d n = Nat.fib (n + 1)
  induction n using Nat.twoStepInduction with
  | zero => exact hd0
  | one => exact hd1
  | more m ih0 ih1 => rw [hrec m, ih1, ih0, add_comm, ← Nat.fib_add_two]

private def avoids231And321And2143DecompEquiv (m : ℕ) :
    {ω : Perm (Fin (m + 1)) // ω.AvoidsPattern PatternPerm.perm231 ∧
        ω.AvoidsPattern PatternPerm.perm321 ∧ ω.AvoidsPattern PatternPerm.perm2143} ≃
      {τ : Perm (Fin m) // τ.AvoidsPattern PatternPerm.perm231 ∧
        τ.AvoidsPattern PatternPerm.perm321 ∧ τ.AvoidsPattern PatternPerm.perm2143} ⊕ Fin m where
  toFun ω :=
    if h0 : (ω.val ⟨0, by omega⟩).val = 0 then
      let p := avoids231And321DecompEquiv (m + 1) (by omega) ⟨ω.val, ω.property.1, ω.property.2.1⟩
      have hp1 : p.1.val = 0 := (congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).trans h0
      Sum.inl ⟨castPerm (by omega : m + 1 - 1 - p.1.val = m) p.2.val, by
        have hdecomp := decomp_eq_of_avoids (by omega) ω.property.1 ω.property.2.1
        have h2143 := ω.property.2.2
        rw [← hdecomp, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm2143_headLastPerm_iff] at h2143
        rcases h2143 with ⟨_, hτ2143⟩ | ⟨hk1, _⟩
        · rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff]
          exact ⟨p.2.property.1, p.2.property.2, hτ2143⟩
        · rw [fst_avoids231And321DecompEquiv] at hk1
          dsimp only at hk1; omega⟩
    else Sum.inr ⟨(ω.val ⟨0, by omega⟩).val - 1, by have := (ω.val ⟨0, by omega⟩).isLt; omega⟩
  invFun
    | Sum.inl τ =>
      ⟨castPerm (by omega : 0 + 1 + m = m + 1) (directSum (headLastPerm 0) τ.val), by
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff,
          avoidsPattern_directSum_perm2143_headLastPerm_iff]
        exact ⟨⟨headLastPerm_avoidsPattern_perm231 0, τ.property.1⟩,
          ⟨headLastPerm_avoidsPattern_perm321 0, τ.property.2.1⟩, Or.inl ⟨rfl, τ.property.2.2⟩⟩⟩
    | Sum.inr j =>
      ⟨castPerm (by omega : (j.val + 1) + 1 + (m + 1 - 1 - (j.val + 1)) = m + 1)
          (directSum (headLastPerm (j.val + 1)) (1 : Perm (Fin (m + 1 - 1 - (j.val + 1))))), by
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff,
          avoidsPattern_directSum_perm2143_headLastPerm_iff]
        exact ⟨⟨headLastPerm_avoidsPattern_perm231 _, one_avoidsPattern_perm231 _⟩,
          ⟨headLastPerm_avoidsPattern_perm321 _, one_avoidsPattern_perm321 _⟩,
          Or.inr ⟨Nat.succ_pos _, rfl⟩⟩⟩
  left_inv ω := by
    have hdecomp := decomp_eq_of_avoids (by omega) ω.property.1 ω.property.2.1
    set p := avoids231And321DecompEquiv (m + 1) (by omega) ⟨ω.val, ω.property.1, ω.property.2.1⟩
    dsimp only
    split_ifs with h0
    · have hp1 : p.1.val = 0 := (congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).trans h0
      refine Subtype.ext <| (eq_castPerm_of_castPerm_eq (n := m + 1) hp1.symm
        (by omega : m + 1 - 1 - 0 = m + 1 - 1 - p.1.val)
        (by omega) (by omega) _ _ ?_).trans hdecomp
      rw [castPerm_castPerm, castPerm_refl]
    · apply Subtype.ext
      have h2143 := ω.property.2.2
      rw [← hdecomp, avoidsPattern_castPerm_iff,
        avoidsPattern_directSum_perm2143_headLastPerm_iff] at h2143
      have hne0 : p.1.val ≠ 0 := fun hz ↦
        h0 ((congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).symm.trans hz)
      have hτ1 : p.2.val = 1 := by
        rcases h2143 with ⟨hkz, _⟩ | ⟨_, hτ⟩
        · exact absurd hkz hne0
        · exact hτ
      have hk_eq : (ω.val ⟨0, by omega⟩).val - 1 + 1 = p.1.val := by
        have : p.1 = ω.val ⟨0, by omega⟩ := fst_avoids231And321DecompEquiv _ _ _
        have := congrArg Fin.val this; omega
      refine (eq_castPerm_of_castPerm_eq (n := m + 1) hk_eq
        (by omega : m + 1 - 1 - ((ω.val ⟨0, by omega⟩).val - 1 + 1) = m + 1 - 1 - p.1.val)
        (by omega) (by omega) _ _ ?_).trans hdecomp
      rw [hτ1, castPerm_one]
  right_inv
    | Sum.inl τ => by
      let ω := castPerm (by omega : 0 + 1 + m = m + 1) (directSum (headLastPerm 0) τ.val)
      have h0 : (ω ⟨0, by omega⟩).val = 0 := head_castPerm_directSum_headLastPerm _ _ _
      dsimp only; rw [dite_eq_left h0]; congr 1; apply Subtype.ext
      have hω_av : ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 := by
        dsimp [ω]
        rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
          avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff]
        exact ⟨⟨headLastPerm_avoidsPattern_perm231 0, τ.property.1⟩,
          ⟨headLastPerm_avoidsPattern_perm321 0, τ.property.2.1⟩⟩
      have hdecomp := decomp_eq_of_avoids (by omega) hω_av.1 hω_av.2
      have hp1 :
          (avoids231And321DecompEquiv (m + 1) (by omega) ⟨ω, hω_av.1, hω_av.2⟩).1.val = 0 :=
        (congrArg Fin.val (fst_avoids231And321DecompEquiv _ _ _)).trans h0
      exact castPerm_eq_of_directSum_headLastPerm hp1 (by omega) _ _ _ _ hdecomp
    | Sum.inr j => by
      have h0 : (castPerm (by omega : (j.val + 1) + 1 + (m + 1 - 1 - (j.val + 1)) = m + 1)
          (directSum (headLastPerm (j.val + 1)) (1 : Perm (Fin (m + 1 - 1 - (j.val + 1)))))
          ⟨0, by omega⟩).val = j.val + 1 := head_castPerm_directSum_headLastPerm _ _ _
      have hne : (castPerm (by omega : (j.val + 1) + 1 + (m + 1 - 1 - (j.val + 1)) = m + 1)
          (directSum (headLastPerm (j.val + 1)) (1 : Perm (Fin (m + 1 - 1 - (j.val + 1)))))
          ⟨0, by omega⟩).val ≠ 0 := by rw [h0]; omega
      dsimp only; rw [dite_eq_right hne]
      exact congrArg Sum.inr (Fin.ext (by change _ - 1 = j.val; rw [h0]; omega))

/-- **Mansour enumeration of `S_n(231, 321, 2143)`**: for all `n : ℕ`, the number of
`(231, 321, 2143)`-avoiding permutations of `Fin n` equals `n.choose 2 + 1`. -/
theorem card_avoids_perm231_perm321_perm2143 (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm2143).card = n.choose 2 + 1 := by
  let e : ℕ → ℕ := fun m ↦ (Finset.univ.filter fun ω : Perm (Fin m) ↦
    ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
      ω.AvoidsPattern PatternPerm.perm2143).card
  have he0 : e 0 = (0 : ℕ).choose 2 + 1 := by decide
  have hrec : ∀ m : ℕ, e (m + 1) = e m + m := fun m ↦ by
    simpa only [Fintype.card_subtype, Fintype.card_sum, Fintype.card_fin] using
      Fintype.card_congr (avoids231And321And2143DecompEquiv m)
  change e n = n.choose 2 + 1
  induction n with
  | zero => exact he0
  | succ m ih =>
    rw [hrec m, ih, Nat.choose_succ_succ m 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    omega

end Enumerations

section Witnesses

/-- Concrete `n = 4` enumeration checks for the five classical `(231, 321)`-avoiding subclasses:
`|S_4(231, 321)| = 8`, `|S_4(231, 321, 132)| = 4`, `|S_4(231, 321, 213)| = 4`,
`|S_4(231, 321, 312)| = 5`, and `|S_4(231, 321, 2143)| = 7`. -/
theorem simionSchmidt_classical_fin4_witnesses :
    (Finset.univ.filter fun ω : Perm (Fin 4) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321).card = 8 ∧
      (Finset.univ.filter fun ω : Perm (Fin 4) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm132).card = 4 ∧
      (Finset.univ.filter fun ω : Perm (Fin 4) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm213).card = 4 ∧
      (Finset.univ.filter fun ω : Perm (Fin 4) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm312).card = 5 ∧
      (Finset.univ.filter fun ω : Perm (Fin 4) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm2143).card = 7 := by
  decide

end Witnesses

end Equiv.Perm
