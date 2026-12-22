module

public import PaperLib.Combinatorics.LatticePath.GenDyck
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Combinatorics.Analytic.SaddlePoint
import PaperLib.Combinatorics.Enumerative.LukasiewiczSeries
import Mathlib.Topology.Algebra.Polynomial

/-!
# Generalized `m`-Dyck Paths: Full-Path Closing and Descent Bounds

Full-path closing reductions for open height-bounded and descent-bounded generalized `m`-Dyck
paths, explicit bijection between closed descent-bounded `m`-Dyck paths and bounded-step
Łukasiewicz excursions, and the Lagrange–Bürmann saddle-point exponential bound separating
descent-bounded paths from unconstrained `m`-Dyck paths.

## Main declarations

- `Combinatorics.card_genDyckFinset_le_full`,
  `Combinatorics.card_genDyckFinset_le_full_unbounded`: full-path closing bounds reducing open
  height-bounded (and descent-bounded) generalized `m`-Dyck path counts to closed paths of length
  `t * (m + 1)` with `t ≤ (s + 4 * h) / (m + 1)`.
- `Combinatorics.phiPoly`, `Combinatorics.gammaConst`,
  `Combinatorics.existsUnique_saddle_phiPoly`, `Combinatorics.saddleTau`,
  `Combinatorics.alphaConst`: characteristic step polynomial $\phi_{m,d}(x) = \sum_{i=0}^d x^{mi}$,
  unconstrained growth base $\gamma_m = (m + 1)(1 + 1/m)^m$, unique positive saddle point
  $\tau_{m,d} \in (0, 1]$, and descent-bounded growth base $\alpha_{m,d} = (\phi'_{m,d}(\tau))^m$.
- `Combinatorics.card_genDyckFinset_closed_descent_le`, `Combinatorics.alphaConst_lt_gammaConst`,
  `Combinatorics.gammaConst_lt_mul_exp`: Lagrange–Bürmann saddle-point upper bound on closed
  descent-bounded `m`-Dyck paths and strict exponential growth-rate separation
  $\alpha_{m,d} < \gamma_m < (m + 1) e$.
- `Combinatorics.genDyckDescent_witness_one_two`,
  `Combinatorics.card_genDyckFinset_descent_lt_unbounded`: non-vacuity and separation witnesses at
  `m = 1, d = 2` and between descent-bounded and unconstrained closed paths.

## References

* Adam Sanitt, John Talbot, *The density Tur\'an problem for hypergraphs*, arXiv:2108.13709
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Combinatorics

/-! ### Full-path closing lemmas -/

section FullPathClosing

private theorem isHeightBounded_cast {m s₁ s₂ j₁ j₂ l₁ l₂ h : ℕ}
    (hs : s₁ = s₂) (hj : j₁ = j₂) (hl : l₁ = l₂) {p : GenDyckPath m s₁ j₁ l₁}
    (hp : p.IsHeightBounded h) : (p.cast hs hj hl).IsHeightBounded h := by
  subst hs hj hl; simpa using hp

private theorem isDescentBounded_cast {m s₁ s₂ j₁ j₂ l₁ l₂ d : ℕ}
    (hs : s₁ = s₂) (hj : j₁ = j₂) (hl : l₁ = l₂) {p : GenDyckPath m s₁ j₁ l₁}
    (hp : p.IsDescentBounded d) : (p.cast hs hj hl).IsDescentBounded d := by
  subst hs hj hl; simpa using hp

private theorem isDescentBounded_append_of_step_zero_rise
    {m s₁ s₂ j k l d : ℕ} {p : GenDyckPath m s₁ j k} {q : GenDyckPath m s₂ k l}
    (hs₂ : 1 ≤ s₂) (hp : p.IsDescentBounded d) (hq : q.IsDescentBounded d)
    (hq0 : q.steps ⟨0, hs₂⟩ = .rise) : (p.append q).IsDescentBounded d := by
  intro a b hab _ hfall
  have hne : ¬ (a ≤ s₁ ∧ s₁ < b) := by
    rintro ⟨ha, hb⟩
    have hst := hfall (Fin.natAdd s₁ ⟨0, hs₂⟩) (by simpa using ha) (by simpa using hb)
    rw [GenDyckPath.steps_append_natAdd, hq0] at hst; cases hst
  by_cases hb1 : b ≤ s₁
  · exact hp a b hab hb1 fun i hi1 hi2 ↦ by
      simpa using hfall (Fin.castAdd s₂ i) (by simpa using hi1) (by simpa using hi2)
  · have hsub := hq (a - s₁) (b - s₁) (by omega) (by omega) fun i hi1 hi2 ↦ by
      simpa using hfall (Fin.natAdd s₁ i) (by simp; omega) (by simp; omega)
    omega

private theorem isDescentBounded_append_of_last_rise
    {m s₁ s₂ j k l d : ℕ} {p : GenDyckPath m s₁ j k} {q : GenDyckPath m s₂ k l}
    (hs₁ : 1 ≤ s₁) (hp : p.IsDescentBounded d) (hq : q.IsDescentBounded d)
    (hplast : p.steps ⟨s₁ - 1, by omega⟩ = .rise) : (p.append q).IsDescentBounded d := by
  intro a b hab _ hfall
  have hne : ¬ (a ≤ s₁ - 1 ∧ s₁ - 1 < b) := by
    rintro ⟨ha, hb⟩
    have hst := hfall (Fin.castAdd s₂ ⟨s₁ - 1, by omega⟩) (by simpa using ha) (by simpa using hb)
    rw [GenDyckPath.steps_append_castAdd, hplast] at hst; cases hst
  by_cases hb1 : b ≤ s₁ - 1
  · exact hp a b hab (by omega) fun i hi1 hi2 ↦ by
      simpa using hfall (Fin.castAdd s₂ i) (by simpa using hi1) (by simpa using hi2)
  · have hsub := hq (a - s₁) (b - s₁) (by omega) (by omega) fun i hi1 hi2 ↦ by
      simpa using hfall (Fin.natAdd s₁ i) (by simp; omega) (by simp; omega)
    omega

private theorem last_step_rise_of_height_eq {m s h : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (p : GenDyckPath m s 0 h) (hp : p.IsHeightBounded h) : p.steps ⟨s - 1, by omega⟩ = .rise := by
  by_contra hne
  have hfall : p.steps ⟨s - 1, by omega⟩ = .fall := by
    cases hst : p.steps ⟨s - 1, by omega⟩ <;> [exact absurd hst hne; rfl]
  have hsuc := p.height_succ (k := s - 1) (by omega)
  rw [show s - 1 + 1 = s by omega, p.height_self, hfall, stepDelta_fall] at hsuc
  have hbd := hp (s - 1) (by omega); omega

private theorem isDescentBounded_singleRise (m j d : ℕ) :
    (GenDyckPath.singleRise m j).IsDescentBounded d := fun a b hab _ hfall ↦ by
  by_cases hlt : a < b
  · have h := hfall ⟨a, by omega⟩ le_rfl hlt; rw [GenDyckPath.steps_singleRise] at h; cases h
  · omega

private theorem isDescentBounded_singleFall {m j d : ℕ} (hj : m ≤ j) (_hd : 1 ≤ d) :
    (GenDyckPath.singleFall m j hj).IsDescentBounded d := fun _ _ _ _ _ ↦ by omega

private theorem isHeightBounded_singleRise {m j h : ℕ} (hjh : j + 1 ≤ h) :
    (GenDyckPath.singleRise m j).IsHeightBounded h := fun k _ ↦ by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp only [GenDyckPath.height_zero]; omega
  · rw [show k = (k - 1) + 1 by omega, GenDyckPath.height_singleRise_succ]; exact hjh

private theorem isHeightBounded_singleFall {m j h : ℕ} (hj : m ≤ j) (hjh : j ≤ h) :
    (GenDyckPath.singleFall m j hj).IsHeightBounded h := fun k _ ↦ by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp only [GenDyckPath.height_zero]; exact hjh
  · rw [show k = (k - 1) + 1 by omega, GenDyckPath.height_singleFall_succ]; omega

private def fallRiseCycle (m : ℕ) (hm : 2 ≤ m) :
    ∀ (j q : ℕ), q * (m - 1) + 1 ≤ j → GenDyckPath m (2 * q) j (j - q * (m - 1))
  | j, 0, _ => (GenDyckPath.empty m j).cast rfl rfl (by simp)
  | j, q + 1, hjq =>
    have hmul : (q + 1) * (m - 1) = q * (m - 1) + (m - 1) := Nat.succ_mul q (m - 1)
    let blk := ((GenDyckPath.singleFall m j (by omega)).append
      (GenDyckPath.singleRise m (j - m))).cast rfl rfl (by omega : j - m + 1 = j - (m - 1))
    (blk.append (fallRiseCycle m hm (j - (m - 1)) q (by omega))).cast (by omega) rfl (by omega)

private theorem isHeightBounded_fallRiseCycle {m : ℕ} (hm : 2 ≤ m) :
    ∀ (j q : ℕ) (hjq : q * (m - 1) + 1 ≤ j), (fallRiseCycle m hm j q hjq).IsHeightBounded j
  | j, 0, _ => isHeightBounded_cast rfl rfl (by simp) fun _ _ ↦ by simp
  | j, q + 1, hjq => by
    have hmul : (q + 1) * (m - 1) = q * (m - 1) + (m - 1) := Nat.succ_mul q (m - 1)
    have hblk := (isHeightBounded_singleFall (m := m) (j := j) (by omega) le_rfl).append
      (isHeightBounded_singleRise (m := m) (j := j - m) (by omega))
    exact isHeightBounded_cast (by omega) rfl (by omega)
      ((isHeightBounded_cast rfl rfl (by omega) hblk).append
        ((isHeightBounded_fallRiseCycle hm (j - (m - 1)) q (by omega)).mono (Nat.sub_le j (m - 1))))

private theorem isDescentBounded_fallRiseCycle {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) :
    ∀ (j q : ℕ) (hjq : q * (m - 1) + 1 ≤ j), (fallRiseCycle m hm j q hjq).IsDescentBounded d
  | j, 0, _ => isDescentBounded_cast rfl rfl (by simp) fun _ _ _ _ _ ↦ by omega
  | j, q + 1, hjq => by
    have hmul : (q + 1) * (m - 1) = q * (m - 1) + (m - 1) := Nat.succ_mul q (m - 1)
    have hjm : m ≤ j := by omega
    let blk0 := (GenDyckPath.singleFall m j hjm).append (GenDyckPath.singleRise m (j - m))
    have hblk_d := isDescentBounded_cast rfl rfl (by omega : j - m + 1 = j - (m - 1))
      (isDescentBounded_append_of_step_zero_rise le_rfl (isDescentBounded_singleFall hjm hd)
        (isDescentBounded_singleRise m (j - m) d) (GenDyckPath.steps_singleRise m (j - m) 0))
    have hblk_last : (blk0.cast rfl rfl (by omega : j - m + 1 = j - (m - 1))).steps
        ⟨1, by omega⟩ = .rise := by
      rw [GenDyckPath.steps_cast, show (⟨1, by omega⟩ : Fin 2).cast rfl =
        Fin.natAdd 1 (0 : Fin 1) from Fin.ext (by simp), GenDyckPath.steps_append_natAdd,
        GenDyckPath.steps_singleRise]
    exact isDescentBounded_cast (by omega) rfl (by omega)
      (isDescentBounded_append_of_last_rise (by omega) hblk_d
        (isDescentBounded_fallRiseCycle hm hd (j - (m - 1)) q (by omega)) hblk_last)

private def fallTwoRiseCycle : ∀ (j q : ℕ), q + 2 ≤ j → GenDyckPath 1 (3 * q) j (j - q)
  | j, 0, _ => (GenDyckPath.empty 1 j).cast rfl rfl (by simp)
  | j, q + 1, hjq =>
    let blk : GenDyckPath 1 3 j (j - 1) := (((GenDyckPath.singleFall 1 j (by omega)).append
      (GenDyckPath.singleFall 1 (j - 1) (by omega))).append
      (GenDyckPath.singleRise 1 (j - 2))).cast rfl rfl (by omega)
    (blk.append (fallTwoRiseCycle (j - 1) q (by omega))).cast (by omega) rfl (by omega)

private theorem isHeightBounded_fallTwoRiseCycle :
    ∀ (j q : ℕ) (hjq : q + 2 ≤ j), (fallTwoRiseCycle j q hjq).IsHeightBounded j
  | j, 0, _ => isHeightBounded_cast rfl rfl (by simp) fun _ _ ↦ by simp
  | j, q + 1, hjq => by
    have hblk := ((isHeightBounded_singleFall (m := 1) (j := j) (by omega) le_rfl).append
      (isHeightBounded_singleFall (m := 1) (j := j - 1) (by omega) (by omega))).append
      (isHeightBounded_singleRise (m := 1) (j := j - 2) (by omega))
    exact isHeightBounded_cast (by omega) rfl (by omega)
      ((isHeightBounded_cast rfl rfl (by omega) hblk).append
        ((isHeightBounded_fallTwoRiseCycle (j - 1) q (by omega)).mono (Nat.sub_le j 1)))

private theorem isDescentBounded_fallTwoRiseCycle {d : ℕ} (hd : 2 ≤ d) :
    ∀ (j q : ℕ) (hjq : q + 2 ≤ j), (fallTwoRiseCycle j q hjq).IsDescentBounded d
  | j, 0, _ => isDescentBounded_cast rfl rfl (by simp) fun _ _ _ _ _ ↦ by omega
  | j, q + 1, hjq => by
    let blk0 := ((GenDyckPath.singleFall 1 j (by omega)).append
      (GenDyckPath.singleFall 1 (j - 1) (by omega))).append (GenDyckPath.singleRise 1 (j - 2))
    have hblk2 : ((GenDyckPath.singleFall 1 j (by omega)).append
        (GenDyckPath.singleFall 1 (j - 1) (by omega))).IsDescentBounded d := fun _ _ _ _ _ ↦ by
      omega
    have hblk_d := isDescentBounded_cast rfl rfl (by omega : j - 2 + 1 = j - 1)
      (isDescentBounded_append_of_step_zero_rise le_rfl hblk2
        (isDescentBounded_singleRise 1 (j - 2) d) (GenDyckPath.steps_singleRise 1 (j - 2) 0))
    have hblk_last : (blk0.cast rfl rfl (by omega : j - 2 + 1 = j - 1)).steps
        ⟨2, by omega⟩ = .rise := by
      rw [GenDyckPath.steps_cast, show (⟨2, by omega⟩ : Fin 3).cast rfl =
        Fin.natAdd 2 (0 : Fin 1) from Fin.ext (by simp), GenDyckPath.steps_append_natAdd,
        GenDyckPath.steps_singleRise]
    exact isDescentBounded_cast (by omega) rfl (by omega)
      (isDescentBounded_append_of_last_rise (by omega) hblk_d
        (isDescentBounded_fallTwoRiseCycle hd (j - 1) q (by omega)) hblk_last)

private theorem steps_last_fallTwoRiseCycle :
    ∀ (j q : ℕ) (hq : 1 ≤ q) (hjq : q + 2 ≤ j),
      (fallTwoRiseCycle j q hjq).steps ⟨3 * q - 1, by omega⟩ = .rise
  | _, 0, hq, _ => by omega
  | j, 1, _, hjq => by
    change ((((GenDyckPath.singleFall 1 j (by omega)).append
      (GenDyckPath.singleFall 1 (j - 1) (by omega))).append
      (GenDyckPath.singleRise 1 (j - 2))).cast rfl rfl (by omega) |>.append
      (fallTwoRiseCycle (j - 1) 0 (by omega))).steps
      ((⟨3 * 1 - 1, by omega⟩ : Fin (3 * 1)).cast (by omega)) = .rise
    rw [show (⟨3 * 1 - 1, by omega⟩ : Fin (3 * 1)).cast (by omega : 3 * 1 = 3 + 3 * 0) =
      Fin.castAdd (3 * 0) ⟨2, by omega⟩ from Fin.ext (by simp), GenDyckPath.steps_append_castAdd,
      GenDyckPath.steps_cast, show (⟨2, by omega⟩ : Fin 3).cast rfl = Fin.natAdd 2 (0 : Fin 1) from
        Fin.ext (by simp), GenDyckPath.steps_append_natAdd, GenDyckPath.steps_singleRise]
  | j, q + 2, _, hjq => by
    have hih := steps_last_fallTwoRiseCycle (j - 1) (q + 1) (by omega) (by omega)
    change ((((GenDyckPath.singleFall 1 j (by omega)).append
        (GenDyckPath.singleFall 1 (j - 1) (by omega))).append
        (GenDyckPath.singleRise 1 (j - 2))).cast rfl rfl (by omega) |>.append
        (fallTwoRiseCycle (j - 1) (q + 1) (by omega))).steps
        ((⟨3 * (q + 2) - 1, by omega⟩ : Fin (3 * (q + 2))).cast (by omega)) = .rise
    rw [show (⟨3 * (q + 2) - 1, by omega⟩ : Fin (3 * (q + 2))).cast
        (by omega : 3 * (q + 2) = 3 + 3 * (q + 1)) =
        Fin.natAdd 3 ⟨3 * (q + 1) - 1, by omega⟩ from Fin.ext (by simp; omega),
      GenDyckPath.steps_append_natAdd]; exact hih

private theorem card_genDyckFinset_empty_of_height_lt {m s l h : ℕ} {d? : Option ℕ}
    (hlh : h < l) : ∃ t ≤ (s + 4 * h) / (m + 1),
      (genDyckFinset m s 0 l (some h) d?).card ≤
        (genDyckFinset m (t * (m + 1)) 0 0 (some h) d?).card := by
  refine ⟨0, Nat.zero_le _, ?_⟩
  have hempty : genDyckFinset m s 0 l (some h) d? = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; rw [mem_genDyckFinset_iff] at hp
    have hbd := hp.1 h rfl s le_rfl; rw [GenDyckPath.height_self] at hbd; omega
  simp [hempty]

private theorem card_le_full_of_suffix {m s h l k : ℕ} {d? : Option ℕ}
    (hk : k ≤ 4 * h) (sfx : GenDyckPath m k l 0)
    (hsfx_mem : ∀ p ∈ genDyckFinset m s 0 l (some h) d?,
      p.append sfx ∈ genDyckFinset m (s + k) 0 0 (some h) d?) :
    ∃ t ≤ (s + 4 * h) / (m + 1),
      (genDyckFinset m s 0 l (some h) d?).card ≤
        (genDyckFinset m (t * (m + 1)) 0 0 (some h) d?).card := by
  by_cases hne : (genDyckFinset m s 0 l (some h) d?).Nonempty
  · obtain ⟨p₀, _⟩ := hne
    let t := (p₀.append sfx).fallCount
    have hmul : (m + 1) * t = s + k := (p₀.append sfx).mul_add_one_fallCount_eq
    refine ⟨t, (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by rw [mul_comm, hmul]; omega),
      card_genDyckFinset_le_of_injOn
        (fun p ↦ (p.append sfx).cast (by rw [mul_comm, hmul]) rfl rfl) ?_ ?_⟩
    · intro p hp; have happ := hsfx_mem p hp; rw [mem_genDyckFinset_iff] at happ ⊢
      exact ⟨fun h' hh' ↦ isHeightBounded_cast (by rw [mul_comm, hmul]) rfl rfl (happ.1 h' hh'),
        fun d' hd' ↦ isDescentBounded_cast (by rw [mul_comm, hmul]) rfl rfl (happ.2 d' hd')⟩
    · intro p₁ _ p₂ _ heq
      refine GenDyckPath.append_injective_left sfx (by
        ext i; have hstep := congrArg (fun x ↦ x.steps (i.cast (by rw [mul_comm, hmul]))) heq
        simp only [GenDyckPath.steps_cast, Fin.cast_cast, Fin.cast_eq_self] at hstep; exact hstep)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; exact ⟨0, Nat.zero_le _, by simp [hne]⟩

private theorem card_le_full_of_close_from_top {m s h d l k : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hlh : l ≤ h) (hk : (h - l) + k ≤ 4 * h)
    (sfx₂ : GenDyckPath m k h 0) (hsfx₂_h : sfx₂.IsHeightBounded h)
    (hsfx₂_d : sfx₂.IsDescentBounded d) :
    ∃ t ≤ (s + 4 * h) / (m + 1),
      (genDyckFinset m s 0 l (some h) (some d)).card ≤
        (genDyckFinset m (t * (m + 1)) 0 0 (some h) (some d)).card := by
  let sfx₁ : GenDyckPath m (h - l) l h :=
    (GenDyckPath.repeatRise m l (h - l)).cast rfl rfl (by omega)
  let sfx : GenDyckPath m ((h - l) + k) l 0 := sfx₁.append sfx₂
  have hsfx_h : sfx.IsHeightBounded h := (isHeightBounded_cast rfl rfl (by omega)
    (GenDyckPath.isHeightBounded_repeatRise.mpr (by omega))).append hsfx₂_h
  refine card_le_full_of_suffix hk sfx fun p hp ↦ ?_
  rw [mem_genDyckFinset_iff] at hp ⊢
  have hp_h := hp.1 h rfl; have hp_d := hp.2 d rfl
  refine ⟨fun h' hh' ↦ Option.some.inj hh' ▸ hp_h.append hsfx_h, fun d' hd' ↦ ?_⟩
  obtain rfl := Option.some.inj hd'
  by_cases hlt : l < h
  · have hsfx_d := isDescentBounded_append_of_last_rise (by omega)
      (isDescentBounded_cast rfl rfl (by omega)
        (GenDyckPath.isDescentBounded_repeatRise m l (h - l) d))
      hsfx₂_d (GenDyckPath.steps_repeatRise m l (h - l) ⟨h - l - 1, by omega⟩)
    have hsfx_0 : sfx.steps ⟨0, by omega⟩ = .rise := by
      rw [show (⟨0, by omega⟩ : Fin ((h - l) + k)) = Fin.castAdd k ⟨0, by omega⟩ from Fin.ext rfl,
        GenDyckPath.steps_append_castAdd]
      exact GenDyckPath.steps_repeatRise m l (h - l) ⟨0, by omega⟩
    exact isDescentBounded_append_of_step_zero_rise (by omega) hp_d hsfx_d hsfx_0
  · obtain rfl : l = h := by omega
    have hsfx_d : sfx.IsDescentBounded d := fun a b hab hbs hfall ↦
      hsfx₂_d a b hab (by omega) fun i hi1 hi2 ↦ by
        simpa [sfx] using hfall (Fin.natAdd (l - l) i)
          (by simp only [Fin.val_natAdd, Nat.sub_self, zero_add]; exact hi1)
          (by simp only [Fin.val_natAdd, Nat.sub_self, zero_add]; exact hi2)
    exact isDescentBounded_append_of_last_rise hs hp_d hsfx_d
      (last_step_rise_of_height_eq hm hs p hp_h)

/-- **Full-path closing lemma (height- and descent-bounded).** When `m ≤ h`, `1 ≤ m`, `1 ≤ s`,
`1 ≤ d`, `1 ≤ l`, and `2 ≤ max d m`, open `h`-height-bounded and `d`-descent-bounded
generalized `m`-Dyck paths of length `s` ending at `l` embed into closed paths of length
`t * (m + 1)` with `t ≤ (s + 4 * h) / (m + 1)`. -/
theorem card_genDyckFinset_le_full {h m s d l : ℕ}
    (hmh : m ≤ h) (hm : 1 ≤ m) (hs : 1 ≤ s) (hd : 1 ≤ d) (hl : 1 ≤ l)
    (hmax : 2 ≤ max d m) :
    ∃ t ≤ (s + 4 * h) / (m + 1),
      (genDyckFinset m s 0 l (some h) (some d)).card ≤
        (genDyckFinset m (t * (m + 1)) 0 0 (some h) (some d)).card := by
  by_cases hlh : h < l
  · exact card_genDyckFinset_empty_of_height_lt hlh
  have hl_le : l ≤ h := le_of_not_gt hlh
  by_cases hm2 : 2 ≤ m
  · let q := (h - 1) / (m - 1); let l₀ := h - q * (m - 1)
    have hmod : q * (m - 1) + (h - 1) % (m - 1) = h - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (h - 1) (m - 1)
    have hmod_lt : (h - 1) % (m - 1) < m - 1 := Nat.mod_lt (h - 1) (by omega)
    have hl₀_ge : 1 ≤ l₀ := by dsimp [l₀]; omega
    have hl₀_lt : l₀ < m := by dsimp [l₀]; omega
    have hjq : q * (m - 1) + 1 ≤ h := by omega
    have hq_le : q ≤ h - 1 := Nat.div_le_self (h - 1) (m - 1)
    let sfx₃ : GenDyckPath m ((m - l₀) + 1) l₀ 0 :=
      (((GenDyckPath.repeatRise m l₀ (m - l₀)).cast rfl rfl (by omega)).append
        ((GenDyckPath.singleFall m m le_rfl).cast rfl rfl (Nat.sub_self m)))
    have hsfx₃_0 : sfx₃.steps ⟨0, by omega⟩ = .rise := by
      rw [show (⟨0, by omega⟩ : Fin ((m - l₀) + 1)) = Fin.castAdd 1 ⟨0, by omega⟩ from Fin.ext rfl,
        GenDyckPath.steps_append_castAdd, GenDyckPath.steps_cast, GenDyckPath.steps_repeatRise]
    exact card_le_full_of_close_from_top hm hs hl_le (by omega)
      ((fallRiseCycle m hm2 h q hjq).append sfx₃)
      ((isHeightBounded_fallRiseCycle hm2 h q hjq).append
        ((isHeightBounded_cast rfl rfl (by omega)
          (GenDyckPath.isHeightBounded_repeatRise.mpr (by omega))).append
          (isHeightBounded_cast rfl rfl (Nat.sub_self m) (isHeightBounded_singleFall le_rfl hmh))))
      (isDescentBounded_append_of_step_zero_rise (by omega)
        (isDescentBounded_fallRiseCycle hm2 hd h q hjq)
        (isDescentBounded_append_of_last_rise (by omega)
          (isDescentBounded_cast rfl rfl (by omega)
            (GenDyckPath.isDescentBounded_repeatRise m l₀ (m - l₀) d))
          (isDescentBounded_cast rfl rfl (Nat.sub_self m) (isDescentBounded_singleFall le_rfl hd))
          (GenDyckPath.steps_repeatRise m l₀ (m - l₀) ⟨m - l₀ - 1, by omega⟩)) hsfx₃_0)
  · obtain rfl : m = 1 := by omega
    have hd2 : 2 ≤ d := by omega
    by_cases hh1 : h = 1
    · subst hh1
      exact card_le_full_of_close_from_top le_rfl hs hl_le (by omega)
        ((GenDyckPath.singleFall 1 1 le_rfl).cast rfl rfl (Nat.sub_self 1))
        (isHeightBounded_cast rfl rfl (Nat.sub_self 1) (isHeightBounded_singleFall le_rfl le_rfl))
        (isDescentBounded_cast rfl rfl (Nat.sub_self 1) (isDescentBounded_singleFall le_rfl hd))
    · have hh2 : 2 ≤ h := by omega
      let sfx₂ : GenDyckPath 1 (3 * (h - 2)) h 2 :=
        (fallTwoRiseCycle h (h - 2) (by omega)).cast rfl rfl (by omega)
      let sfx₃ : GenDyckPath 1 2 2 0 := GenDyckPath.repeatFall 1 2 2 (by omega)
      have hsfx₂₃_d : (sfx₂.append sfx₃).IsDescentBounded d := by
        by_cases hh3 : 3 ≤ h
        · exact isDescentBounded_append_of_last_rise (by omega)
            (isDescentBounded_cast rfl rfl (by omega)
              (isDescentBounded_fallTwoRiseCycle hd2 h (h - 2) (by omega)))
            ((GenDyckPath.isDescentBounded_repeatFall (by omega)).mpr hd2)
            (steps_last_fallTwoRiseCycle h (h - 2) (by omega) (by omega))
        · obtain rfl : h = 2 := by omega
          intro a b hab hbs _; omega
      exact card_le_full_of_close_from_top le_rfl hs hl_le (by omega) (sfx₂.append sfx₃)
        ((isHeightBounded_cast rfl rfl (by omega)
          (isHeightBounded_fallTwoRiseCycle h (h - 2) (by omega))).append
          ((GenDyckPath.isHeightBounded_repeatFall (by omega)).mpr hh2)) hsfx₂₃_d

/-- **Full-path closing lemma (height-bounded, descent-unbounded).** When `m ≤ h`, `1 ≤ m`,
`1 ≤ s`, and `1 ≤ l`, open `h`-height-bounded generalized `m`-Dyck paths of length `s` ending at
`l` embed into closed paths of length `t * (m + 1)` with `t ≤ (s + 4 * h) / (m + 1)`. -/
theorem card_genDyckFinset_le_full_unbounded {h m s l : ℕ}
    (hmh : m ≤ h) (hm : 1 ≤ m) (hs : 1 ≤ s) (hl : 1 ≤ l) :
    ∃ t ≤ (s + 4 * h) / (m + 1),
      (genDyckFinset m s 0 l (some h) none).card ≤
        (genDyckFinset m (t * (m + 1)) 0 0 (some h) none).card := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hs; obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' hl
  by_cases hlh : h < l' + 1
  · exact card_genDyckFinset_empty_of_height_lt hlh
  have hl_le : l' + 1 ≤ h := le_of_not_gt hlh
  let q := (l' + 1) / m; let r := (l' + 1) % m
  have hdiv : q * m + r = l' + 1 := by rw [mul_comm]; exact Nat.div_add_mod (l' + 1) m
  have hr_lt : r < m := Nat.mod_lt (l' + 1) hm
  have hq_le : q ≤ h := (Nat.div_le_self (l' + 1) m).trans hl_le
  by_cases hr0 : r = 0
  · refine card_le_full_of_suffix (by omega)
      ((GenDyckPath.repeatFall m (l' + 1) q (by omega)).cast rfl rfl (by omega)) fun p hp ↦ ?_
    rw [mem_genDyckFinset_iff] at hp ⊢
    exact ⟨fun h' hh' ↦ Option.some.inj hh' ▸ (hp.1 h rfl).append (isHeightBounded_cast rfl rfl
      (by omega) ((GenDyckPath.isHeightBounded_repeatFall (by omega)).mpr hl_le)),
      fun _ h' ↦ by cases h'⟩
  · have hqm : q * m ≤ l' + 1 := by omega
    let sfx : GenDyckPath m (q + (m - r + 1)) (l' + 1) 0 :=
      ((GenDyckPath.repeatFall m (l' + 1) q hqm).cast rfl rfl (by omega)).append
        (((GenDyckPath.repeatRise m r (m - r)).cast rfl rfl (by omega)).append
          ((GenDyckPath.singleFall m m le_rfl).cast rfl rfl (Nat.sub_self m)))
    have hsfx_h : sfx.IsHeightBounded h :=
      (isHeightBounded_cast rfl rfl (by omega)
        ((GenDyckPath.isHeightBounded_repeatFall hqm).mpr hl_le)).append
        ((isHeightBounded_cast rfl rfl (by omega)
          (GenDyckPath.isHeightBounded_repeatRise.mpr (by omega))).append
          (isHeightBounded_cast rfl rfl (Nat.sub_self m) (isHeightBounded_singleFall le_rfl hmh)))
    refine card_le_full_of_suffix (by omega) sfx fun p hp ↦ ?_
    rw [mem_genDyckFinset_iff] at hp ⊢
    exact ⟨fun h' hh' ↦ Option.some.inj hh' ▸ (hp.1 h rfl).append hsfx_h,
      fun _ h' ↦ by cases h'⟩

end FullPathClosing

/-! ### Characteristic step polynomial and saddle point -/

section SaddlePointSetup

/-- Characteristic step polynomial $\phi_{m,d}(X) := \sum_{i=0}^{d} X^{m i} \in \mathbb{R}[X]$
encoding bounded descent lengths $\{0, \dots, d\}$ for generalized `m`-Dyck paths. -/
noncomputable def phiPoly (m d : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.X ^ (m * i)

/-- Definitional unfolding lemma for `phiPoly`. -/
theorem phiPoly_def (m d : ℕ) :
    phiPoly m d = ∑ i ∈ Finset.range (d + 1), Polynomial.X ^ (m * i) := rfl

/-- Evaluation formula for `phiPoly m d`. -/
@[simp, grind =] theorem eval_phiPoly (m d : ℕ) (x : ℝ) :
    (phiPoly m d).eval x = ∑ i ∈ Finset.range (d + 1), x ^ (m * i) := by
  rw [phiPoly_def, Polynomial.eval_finsetSum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Unconstrained growth-rate constant $\gamma_m := (m + 1)(1 + 1/m)^m$ for closed generalized
`m`-Dyck paths. -/
noncomputable def gammaConst (m : ℕ) : ℝ := (m + 1 : ℝ) * (1 + 1 / (m : ℝ)) ^ m

/-- Definitional unfolding lemma for `gammaConst`. -/
theorem gammaConst_def (m : ℕ) : gammaConst m = (m + 1 : ℝ) * (1 + 1 / (m : ℝ)) ^ m := rfl

private theorem eval_derivative_phiPoly (m d : ℕ) (x : ℝ) :
    (Polynomial.derivative (phiPoly m d)).eval x =
      ∑ i ∈ Finset.range (d + 1), ((m * i : ℕ) : ℝ) * x ^ (m * i - 1) := by
  rw [phiPoly_def, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

private noncomputable def saddleGap (m d : ℕ) (x : ℝ) : ℝ :=
  (phiPoly m d).eval x - x * (Polynomial.derivative (phiPoly m d)).eval x

private theorem saddleGap_eq (m d : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    saddleGap m d x =
      1 - ∑ i ∈ Finset.range d, (((m * (i + 1) : ℕ) : ℝ) - 1) * x ^ (m * (i + 1)) := by
  rw [saddleGap, eval_phiPoly, eval_derivative_phiPoly,
    Finset.sum_range_succ' (fun i : ℕ ↦ x ^ (m * i)) d,
    Finset.sum_range_succ' (fun i : ℕ ↦ ((m * i : ℕ) : ℝ) * x ^ (m * i - 1)) d]
  simp only [mul_zero, pow_zero, Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  rw [add_comm (∑ i ∈ Finset.range d, x ^ (m * (i + 1))) 1, add_sub_assoc, ← Finset.sum_sub_distrib]
  have hsum : (∑ i ∈ Finset.range d,
        (x ^ (m * (i + 1)) - x * (((m * (i + 1) : ℕ) : ℝ) * x ^ (m * (i + 1) - 1)))) =
      -(∑ i ∈ Finset.range d, (((m * (i + 1) : ℕ) : ℝ) - 1) * x ^ (m * (i + 1))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmi : 1 ≤ m * (i + 1) := Nat.mul_pos hm (Nat.succ_pos i)
    rw [← mul_assoc, mul_comm x ((m * (i + 1) : ℕ) : ℝ), mul_assoc,
      ← pow_succ' x (m * (i + 1) - 1), Nat.sub_add_cancel hmi]; ring
  linarith

private theorem two_le_mul_of_max {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) :
    2 ≤ m * d := by
  rcases le_max_iff.mp hmax with hd2 | hm2
  · exact Nat.le_trans hd2 (Nat.le_mul_of_pos_left d hm)
  · exact Nat.le_trans hm2 (Nat.le_mul_of_pos_right m hd)

private theorem saddleGap_one_nonpos {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) :
    saddleGap m d 1 ≤ 0 := by
  rw [saddleGap_eq m d hm 1]
  let g : ℕ → ℝ := fun i ↦ (((m * (i + 1) : ℕ) : ℝ) - 1) * (1 : ℝ) ^ (m * (i + 1))
  have hterm : 1 ≤ g (d - 1) := by
    dsimp [g]; rw [Nat.sub_add_cancel hd, one_pow, mul_one]
    have h2 : (2 : ℝ) ≤ ((m * d : ℕ) : ℝ) := by exact_mod_cast two_le_mul_of_max hm hd hmax
    linarith
  have hle : g (d - 1) ≤ ∑ i ∈ Finset.range d, g i := Finset.single_le_sum (fun i _ ↦ by
    dsimp [g]; rw [one_pow, mul_one]
    have h1 : (1 : ℝ) ≤ ((m * (i + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hm (Nat.succ_pos i)
    linarith) (Finset.mem_range.mpr (by omega))
  dsimp [g] at hterm hle; linarith

private theorem strictAntiOn_saddleGap {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hmax : 2 ≤ max d m) : StrictAntiOn (saddleGap m d) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy; rw [saddleGap_eq m d hm x, saddleGap_eq m d hm y]
  have hmd := two_le_mul_of_max hm hd hmax
  have hsum : (∑ i ∈ Finset.range d, (((m * (i + 1) : ℕ) : ℝ) - 1) * x ^ (m * (i + 1))) <
      ∑ i ∈ Finset.range d, (((m * (i + 1) : ℕ) : ℝ) - 1) * y ^ (m * (i + 1)) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨d - 1, Finset.mem_range.mpr (by omega), ?_⟩
    · have h1 : (1 : ℝ) ≤ ((m * (i + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hm (Nat.succ_pos i)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le (m * (i + 1))) (by linarith)
    · rw [Nat.sub_add_cancel hd]
      have h2 : (2 : ℝ) ≤ ((m * d : ℕ) : ℝ) := by exact_mod_cast hmd
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by omega)) (by linarith)
  linarith

/-- **Existence and uniqueness of the positive saddle point.** When `1 ≤ m`, `1 ≤ d`, and
`2 ≤ max d m`, there exists a unique `τ > 0` satisfying
`(phiPoly m d).eval τ = τ * (Polynomial.derivative (phiPoly m d)).eval τ`. -/
theorem existsUnique_saddle_phiPoly {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) :
    ∃! τ : ℝ, 0 < τ ∧ (phiPoly m d).eval τ = τ * (Polynomial.derivative (phiPoly m d)).eval τ := by
  have hcont : ContinuousOn (saddleGap m d) (Set.Icc 0 1) := by
    have hpoly : saddleGap m d =
        fun x ↦ (phiPoly m d - Polynomial.X * Polynomial.derivative (phiPoly m d)).eval x := by
      ext x; simp [saddleGap]
    rw [hpoly]
    exact (phiPoly m d - Polynomial.X * Polynomial.derivative (phiPoly m d)).continuous.continuousOn
  have hg0 : saddleGap m d 0 = 1 := by
    rw [saddleGap_eq m d hm 0]
    have hsum0 : (∑ i ∈ Finset.range d, (((m * (i + 1) : ℕ) : ℝ) - 1) * (0 : ℝ) ^ (m * (i + 1))) =
        0 := Finset.sum_eq_zero fun i _ ↦ by simp [zero_pow (by positivity : m * (i + 1) ≠ 0)]
    rw [hsum0, sub_zero]
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc' zero_le_one hcont
    ⟨saddleGap_one_nonpos hm hd hmax, by rw [hg0]; exact zero_le_one⟩
  have hτ_pos : 0 < τ := by
    rcases hτ_mem.1.eq_or_lt with h0 | hpos
    · rw [← h0, hg0] at hτ_eq; norm_num at hτ_eq
    · exact hpos
  refine ⟨τ, ⟨hτ_pos, sub_eq_zero.mp hτ_eq⟩, fun σ ⟨hσ_pos, hσ_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_saddleGap hm hd hmax).injOn (Set.mem_Ici.mpr hσ_pos.le)
    (Set.mem_Ici.mpr hτ_pos.le) ((sub_eq_zero.mpr hσ_eq).trans hτ_eq.symm)

/-- The unique positive saddle point `τ ∈ (0, 1]` of `phiPoly m d` when `1 ≤ m`, `1 ≤ d`, and
`2 ≤ max d m` (defaulting to `1` outside the domain). -/
noncomputable def saddleTau (m d : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ 1 ≤ d ∧ 2 ≤ max d m then
    (existsUnique_saddle_phiPoly h.1 h.2.1 h.2.2).choose
  else 1

/-- Specification of `saddleTau m d` on its domain `1 ≤ m`, `1 ≤ d`, `2 ≤ max d m`. -/
theorem saddleTau_spec {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) :
    0 < saddleTau m d ∧ (phiPoly m d).eval (saddleTau m d) =
      saddleTau m d * (Polynomial.derivative (phiPoly m d)).eval (saddleTau m d) := by
  have h : 1 ≤ m ∧ 1 ≤ d ∧ 2 ≤ max d m := ⟨hm, hd, hmax⟩
  simpa [saddleTau, h] using ((existsUnique_saddle_phiPoly hm hd hmax).choose_spec).1

/-- Uniqueness characterization of `saddleTau m d`. -/
theorem saddleTau_eq_iff {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) {τ : ℝ} :
    saddleTau m d = τ ↔
      0 < τ ∧ (phiPoly m d).eval τ = τ * (Polynomial.derivative (phiPoly m d)).eval τ :=
  ⟨fun h ↦ h ▸ saddleTau_spec hm hd hmax,
   fun hτ ↦ (existsUnique_saddle_phiPoly hm hd hmax).unique (saddleTau_spec hm hd hmax) hτ⟩

/-- Positivity of `saddleTau m d`. -/
theorem saddleTau_pos {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) :
    0 < saddleTau m d := (saddleTau_spec hm hd hmax).1

/-- Saddle-point equation at `τ = saddleTau m d`. -/
theorem phiPoly_eq_tau_mul_deriv {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) :
    (phiPoly m d).eval (saddleTau m d) =
      saddleTau m d * (Polynomial.derivative (phiPoly m d)).eval (saddleTau m d) :=
  (saddleTau_spec hm hd hmax).2

/-- Upper bound `saddleTau m d ≤ 1`. -/
theorem saddleTau_le_one {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) :
    saddleTau m d ≤ 1 := by
  by_contra hlt
  have hgap1 := saddleGap_one_nonpos hm hd hmax
  have hgapτ : saddleGap m d (saddleTau m d) = 0 :=
    sub_eq_zero.mpr (phiPoly_eq_tau_mul_deriv hm hd hmax)
  have hlt_gap := strictAntiOn_saddleGap hm hd hmax (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (saddleTau_pos hm hd hmax).le) (not_le.mp hlt)
  linarith

/-- Saddle-point exponential growth base $\alpha_{m,d} := (\phi'_{m,d}(\tau_{m,d}))^m$ for
`d`-descent-bounded generalized `m`-Dyck paths. -/
noncomputable def alphaConst (m d : ℕ) : ℝ :=
  ((Polynomial.derivative (phiPoly m d)).eval (saddleTau m d)) ^ m

/-- Definitional unfolding lemma for `alphaConst`. -/
theorem alphaConst_def (m d : ℕ) :
    alphaConst m d = ((Polynomial.derivative (phiPoly m d)).eval (saddleTau m d)) ^ m := rfl

private theorem one_le_eval_phiPoly {m d : ℕ} {x : ℝ} (hx : 0 ≤ x) : 1 ≤ (phiPoly m d).eval x := by
  rw [eval_phiPoly]
  simpa using Finset.single_le_sum (f := fun i ↦ x ^ (m * i))
    (fun i _ ↦ pow_nonneg hx (m * i)) (Finset.mem_range.mpr (Nat.succ_pos d))

/-- Lower bound `1 ≤ alphaConst m d` on the descent-bounded growth base. -/
theorem one_le_alphaConst {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) :
    1 ≤ alphaConst m d := by
  have hτ_pos := saddleTau_pos hm hd hmax; have hτ_le := saddleTau_le_one hm hd hmax
  have hmul : 1 ≤ saddleTau m d * (Polynomial.derivative (phiPoly m d)).eval (saddleTau m d) :=
    (phiPoly_eq_tau_mul_deriv hm hd hmax) ▸ one_le_eval_phiPoly hτ_pos.le
  rw [alphaConst_def]; exact one_le_pow₀ (by nlinarith)

end SaddlePointSetup

/-! ### Łukasiewicz excursion bijection and Lagrange–Bürmann descent bound -/

section LukasiewiczBijectionAndBound

private def revDelta (m : ℕ) : GenDyckStep → ℤ | .rise => -1 | .fall => (m : ℤ)

private theorem sum_map_stepDelta_eq_neg_revDelta (m : ℕ) :
    ∀ xs : List GenDyckStep, (xs.map (stepDelta m)).sum = -((xs.map (revDelta m)).sum)
  | [] => by simp
  | s :: xs => by
    simp only [List.map_cons, List.sum_cons, sum_map_stepDelta_eq_neg_revDelta m xs]
    cases s <;> simp [revDelta] <;> ring

private def revBlock (c : ℕ) : List GenDyckStep := List.replicate c .fall ++ [.rise]

private def flattenRevBlocks (cs : List ℕ) : List GenDyckStep := (cs.map revBlock).flatten

private theorem flattenRevBlocks_cons (c : ℕ) (cs : List ℕ) :
    flattenRevBlocks (c :: cs) = revBlock c ++ flattenRevBlocks cs := rfl

private theorem flattenRevBlocks_append (as bs : List ℕ) :
    flattenRevBlocks (as ++ bs) = flattenRevBlocks as ++ flattenRevBlocks bs := by
  simp [flattenRevBlocks]

private def parseRevBlocks (acc : ℕ) : List GenDyckStep → List ℕ
  | [] => []
  | .fall :: xs => parseRevBlocks (acc + 1) xs
  | .rise :: xs => acc :: parseRevBlocks 0 xs

private theorem parseRevBlocks_revBlock_append (acc c : ℕ) (xs : List GenDyckStep) :
    parseRevBlocks acc (revBlock c ++ xs) = (acc + c) :: parseRevBlocks 0 xs := by
  induction c generalizing acc with
  | zero => simp [revBlock, parseRevBlocks]
  | succ n ih =>
    simp only [revBlock, List.replicate_succ, List.cons_append, parseRevBlocks]
    rw [← revBlock, ih (acc + 1), show acc + 1 + n = acc + (n + 1) by omega]

private theorem parseRevBlocks_flattenRevBlocks (cs : List ℕ) :
    parseRevBlocks 0 (flattenRevBlocks cs) = cs := by
  induction cs with | nil => rfl | cons c cs ih =>
    rw [flattenRevBlocks_cons, parseRevBlocks_revBlock_append, zero_add, ih]

private theorem flattenRevBlocks_parseRevBlocks (acc : ℕ) (xs : List GenDyckStep)
    (hlast : (acc = 0 ∧ xs = []) ∨ xs.getLast? = some .rise) :
    List.replicate acc .fall ++ xs = flattenRevBlocks (parseRevBlocks acc xs) := by
  induction xs generalizing acc with
  | nil => exact hlast.elim (fun ⟨h, _⟩ ↦ by subst h; rfl) (by simp)
  | cons s xs ih => cases s with
    | fall =>
      have hlast' : xs.getLast? = some .rise := hlast.elim (fun ⟨_, h⟩ ↦ nomatch h) fun h ↦ by
        cases xs with | nil => simp at h | cons _ _ => simpa using h
      rw [show List.replicate acc .fall ++ .fall :: xs = List.replicate (acc + 1) .fall ++ xs by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append],
        parseRevBlocks, ih (acc + 1) (Or.inr hlast')]
    | rise =>
      have hlast' : (0 = 0 ∧ xs = []) ∨ xs.getLast? = some .rise := by
        cases xs with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons _ _ => exact Or.inr (hlast.elim (fun ⟨_, h⟩ ↦ nomatch h) (by simp))
      change List.replicate acc .fall ++ .rise :: xs =
        flattenRevBlocks (acc :: parseRevBlocks 0 xs)
      rw [flattenRevBlocks_cons, ← ih 0 hlast', revBlock]; simp [List.append_assoc]

private theorem length_flattenRevBlocks (cs : List ℕ) :
    (flattenRevBlocks cs).length = cs.sum + cs.length := by
  induction cs with | nil => rfl | cons c cs ih =>
    simp [flattenRevBlocks_cons, revBlock] at ih ⊢; omega

private theorem count_rise_flattenRevBlocks (cs : List ℕ) :
    (flattenRevBlocks cs).count .rise = cs.length := by
  induction cs with | nil => rfl | cons c cs ih =>
    simp [flattenRevBlocks_cons, revBlock, List.count_replicate, ih]

private theorem count_fall_flattenRevBlocks (cs : List ℕ) :
    (flattenRevBlocks cs).count .fall = cs.sum := by
  induction cs with | nil => rfl | cons c cs ih =>
    simp [flattenRevBlocks_cons, revBlock, ih]

private theorem sum_map_revDelta_flattenRevBlocks (m : ℕ) (cs : List ℕ) :
    ((flattenRevBlocks cs).map (revDelta m)).sum =
      (cs.map (fun (c : ℕ) ↦ (c : ℤ) * m - 1)).sum := by
  induction cs with | nil => rfl | cons c cs ih =>
    rw [flattenRevBlocks_cons, revBlock, List.map_append, List.map_append, List.sum_append,
      List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul, ih]
    simp [revDelta]; ring

private def HasMaxFallRun (d : ℕ) (xs : List GenDyckStep) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ xs.length →
    (∀ k (hk : k < xs.length), a ≤ k → k < b → xs[k] = .fall) → b - a ≤ d

private theorem hasMaxFallRun_reverse {d : ℕ} {xs : List GenDyckStep} :
    HasMaxFallRun d xs.reverse ↔ HasMaxFallRun d xs := by
  constructor <;> intro h a b hab hbs hfall
  · refine (h (xs.length - b) (xs.length - a) (by omega) (by simp) fun k hk hk1 hk2 ↦ ?_).trans_eq'
      (by omega)
    rw [List.getElem_reverse]; exact hfall (xs.length - 1 - k)
      (by simp at hk; omega) (by simp at hk; omega) (by simp at hk; omega)
  · rw [List.length_reverse] at hbs
    refine (h (xs.length - b) (xs.length - a) (by omega) (by omega) fun k hk hk1 hk2 ↦ ?_).trans_eq'
      (by omega)
    have hstep := hfall (xs.length - 1 - k) (by simp; omega) (by omega) (by omega)
    rw [List.getElem_reverse] at hstep
    simpa [show xs.length - 1 - (xs.length - 1 - k) = k by omega] using hstep

private theorem mem_parseRevBlocks_le_of_hasMaxFallRun {d : ℕ} :
    ∀ (acc : ℕ) (xs : List GenDyckStep),
      HasMaxFallRun d (List.replicate acc .fall ++ xs) → ∀ c ∈ parseRevBlocks acc xs, c ≤ d
  | _, [], _ => by simp [parseRevBlocks]
  | acc, .fall :: xs, hrun => mem_parseRevBlocks_le_of_hasMaxFallRun (acc + 1) xs (by
      rwa [List.replicate_succ', List.append_assoc, List.singleton_append])
  | acc, .rise :: xs, hrun => by
    intro c hc; simp only [parseRevBlocks, List.mem_cons] at hc
    rcases hc with hca | hc'
    · subst hca; refine hrun 0 c (Nat.zero_le c) (by simp) fun k hk _ hk2 ↦ ?_
      rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hk2),
        List.getElem_replicate]
    · refine mem_parseRevBlocks_le_of_hasMaxFallRun 0 xs (fun a b hab hbs hfall ↦ ?_) c hc'
      simp only [List.length_append, List.length_replicate, zero_add] at hbs
      have hsub := hrun (acc + 1 + a) (acc + 1 + b) (by omega)
        (by simp only [List.length_append, List.length_replicate, List.length_cons]; omega)
        fun k hk hk1 hk2 ↦ ?_
      · omega
      · rw [List.getElem_append_right (by simp; omega)]
        have hlen' : k < acc + (xs.length + 1) := by
          simpa only [List.length_append, List.length_replicate, List.length_cons] using hk
        have hlt0 : k - (acc + 1) < (List.replicate 0 GenDyckStep.fall ++ xs).length := by
          simp only [List.length_append, List.length_replicate, zero_add]; omega
        simpa [show k - acc = (k - (acc + 1)) + 1 by omega] using
          hfall (k - (acc + 1)) hlt0 (by omega) (by omega)

private theorem hasMaxFallRun_flattenRevBlocks {d : ℕ} :
    ∀ (cs : List ℕ), (∀ c ∈ cs, c ≤ d) → HasMaxFallRun d (flattenRevBlocks cs)
  | [], _ => fun a b hab hbs _ ↦ by simp [flattenRevBlocks] at hbs; omega
  | c :: cs, hcs => by
    have hc : c ≤ d := hcs c (by simp)
    have hcs' := hasMaxFallRun_flattenRevBlocks cs fun x hx ↦ hcs x (by simp [hx])
    intro a b hab hbs hfall
    have hsplit : flattenRevBlocks (c :: cs) =
        List.replicate c GenDyckStep.fall ++ (GenDyckStep.rise :: flattenRevBlocks cs) := by
      simp [flattenRevBlocks_cons, revBlock]
    have hget : ∀ k (hk : k < (List.replicate c GenDyckStep.fall ++
          (GenDyckStep.rise :: flattenRevBlocks cs)).length),
        (flattenRevBlocks (c :: cs))[k]'(hsplit ▸ hk) =
          (List.replicate c GenDyckStep.fall ++ (GenDyckStep.rise :: flattenRevBlocks cs))[k]'hk :=
      fun _ _ ↦ by congr 1
    have hnot : ¬ (a ≤ c ∧ c < b) := by
      rintro ⟨hac, hcb⟩
      have hclen : c < (List.replicate c GenDyckStep.fall ++
          (GenDyckStep.rise :: flattenRevBlocks cs)).length := by
        rw [List.length_append, List.length_replicate, List.length_cons]; omega
      have hst := hfall c (hsplit ▸ hclen) hac hcb
      rw [hget c hclen, List.getElem_append_right (by simp)] at hst; simp at hst
    by_cases hbc : b ≤ c
    · omega
    · have hlen_tail : (flattenRevBlocks (c :: cs)).length =
          c + 1 + (flattenRevBlocks cs).length := by
        rw [hsplit, List.length_append, List.length_replicate, List.length_cons]; omega
      have hsub := hcs' (a - (c + 1)) (b - (c + 1)) (by omega) (by omega) fun k hk hk1 hk2 ↦ ?_
      · omega
      · have hlenk : c + 1 + k < (List.replicate c GenDyckStep.fall ++
            (GenDyckStep.rise :: flattenRevBlocks cs)).length := by rw [← hsplit]; omega
        have hst := hfall (c + 1 + k) (hsplit ▸ hlenk) (by omega) (by omega)
        rw [hget (c + 1 + k) hlenk, List.getElem_append_right (by simp; omega)] at hst
        simpa [show c + 1 + k - c = k + 1 by omega] using hst

private theorem sum_map_revDelta_take_flattenRevBlocks_nonneg (m : ℕ) :
    ∀ (cs : List ℕ) (excess : ℤ), 0 ≤ excess →
      (∀ j ≤ cs.length, 0 ≤ excess + ((cs.take j).map (fun (c : ℕ) ↦ (c : ℤ) * m - 1)).sum) →
      ∀ k ≤ (flattenRevBlocks cs).length,
        0 ≤ excess + (((flattenRevBlocks cs).take k).map (revDelta m)).sum
  | [], excess, hex, _, k, hk => by
    simp only [flattenRevBlocks, List.map_nil, List.flatten_nil, List.length_nil, Nat.le_zero] at hk
    subst hk; simpa using hex
  | c :: cs, excess, hex, hpref, k, hk => by
    have hsplit : flattenRevBlocks (c :: cs) =
        List.replicate c GenDyckStep.fall ++ (GenDyckStep.rise :: flattenRevBlocks cs) := by
      simp [flattenRevBlocks_cons, revBlock]
    rw [hsplit] at hk ⊢
    by_cases hkc : k ≤ c
    · rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
        List.map_replicate, List.sum_replicate, nsmul_eq_mul]; simp only [revDelta]; positivity
    · let excess' : ℤ := excess + ((c : ℤ) * m - 1)
      have hex' : 0 ≤ excess' := by simpa [excess'] using hpref 1 (by simp)
      have hpref' : ∀ j ≤ cs.length,
          0 ≤ excess' + ((cs.take j).map (fun (x : ℕ) ↦ (x : ℤ) * m - 1)).sum := fun j hj ↦ by
        have h := hpref (j + 1) (by simp; omega)
        rw [show List.take (j + 1) (c :: cs) = c :: List.take j cs from rfl,
          List.map_cons, List.sum_cons] at h; dsimp [excess']; linarith
      have htake_eq : (List.replicate c GenDyckStep.fall ++
            (GenDyckStep.rise :: flattenRevBlocks cs)).take k =
          (List.replicate c GenDyckStep.fall ++ [GenDyckStep.rise]) ++
            (flattenRevBlocks cs).take (k - (c + 1)) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega),
          show k - (List.replicate c GenDyckStep.fall).length = (k - (c + 1)) + 1 by simp; omega,
          List.take_succ_cons, ← List.singleton_append, ← List.append_assoc]
      rw [htake_eq, List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      simp only [revDelta, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hlen_sub : k - (c + 1) ≤ (flattenRevBlocks cs).length := by
        rw [List.length_append, List.length_replicate, List.length_cons] at hk; omega
      have hih := sum_map_revDelta_take_flattenRevBlocks_nonneg m cs excess' hex' hpref'
        (k - (c + 1)) hlen_sub
      dsimp [excess'] at hih; linarith

private theorem sum_take_ofFn_eq {α : Type*} [AddCommMonoid α] {n : ℕ} (g : Fin n → α)
    {k : ℕ} (hk : k ≤ n) :
    ((List.ofFn g).take k).sum = ∑ i : Fin n, if (i : ℕ) < k then g i else 0 := by
  have htake : (List.ofFn g).take k = List.ofFn (fun j : Fin k ↦ g ⟨j.val, by omega⟩) :=
    List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ by simp
  rw [htake, List.sum_ofFn, ← Finset.sum_filter]
  exact Finset.sum_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi ↦ ⟨⟨i.val, by simpa using hi⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private theorem count_ofFn_eq_card {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (f : Fin n → α) (a : α), (List.ofFn f).count a = #{i : Fin n | f i = a}
  | 0, _, _ => by simp
  | n + 1, f, a => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_card (fun i : Fin n ↦ f i.succ) a]
    conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
    by_cases h : f 0 = a
    · simp [h, eq_comm]; omega
    · simp [h]

private theorem sum_revDelta_take_reverse {m s : ℕ} (steps : Fin s → GenDyckStep)
    (h0 : ∑ i : Fin s, stepDelta m (steps i) = 0) (u : ℕ) :
    (((List.ofFn steps).reverse.take u).map (revDelta m)).sum =
      ∑ i : Fin s, if (i : ℕ) < s - u then stepDelta m (steps i) else 0 := by
  have hfull : ((List.ofFn steps).map (stepDelta m)).sum = 0 := by
    rw [List.map_ofFn, List.sum_ofFn]; exact h0
  have hsplit : (((List.ofFn steps).take (s - u)).map (stepDelta m)).sum +
      (((List.ofFn steps).drop (s - u)).map (stepDelta m)).sum = 0 := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop, hfull]
  have htake : (((List.ofFn steps).take (s - u)).map (stepDelta m)).sum =
      ∑ i : Fin s, if (i : ℕ) < s - u then stepDelta m (steps i) else 0 := by
    rw [← sum_take_ofFn_eq (fun i ↦ stepDelta m (steps i)) (Nat.sub_le s u),
      List.map_take, List.map_ofFn]; rfl
  rw [List.take_reverse, List.length_ofFn, List.map_reverse, List.sum_reverse,
    show (((List.ofFn steps).drop (s - u)).map (revDelta m)).sum =
      -(((List.ofFn steps).drop (s - u)).map (stepDelta m)).sum from by
        rw [sum_map_stepDelta_eq_neg_revDelta, neg_neg]]
  omega

private theorem genDyck_parseRev_spec {m d t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (p : GenDyckPath m (t * (m + 1)) 0 0) (hp : p.IsDescentBounded d) :
    let xs := (List.ofFn p.steps).reverse; let cs := parseRevBlocks 0 xs
    xs = flattenRevBlocks cs ∧ cs.length = t * m ∧ cs.sum = t ∧ ∀ c ∈ cs, c ≤ d := by
  have hs_pos : 0 < t * (m + 1) := Nat.mul_pos ht (Nat.succ_pos m)
  have hp0 : p.steps ⟨0, hs_pos⟩ = .rise := by
    by_contra hne
    have hfall : p.steps ⟨0, hs_pos⟩ = .fall := by
      cases hst : p.steps ⟨0, hs_pos⟩ <;> [exact absurd hst hne; rfl]
    have hge := p.le_height_of_step_fall hs_pos hfall; rw [p.height_zero] at hge; omega
  let xs := (List.ofFn p.steps).reverse
  have hxs_last : xs.getLast? = some .rise := by
    rw [List.getLast?_eq_some_getLast (by simp [xs, hs_pos.ne']), List.getLast_reverse,
      List.head_eq_getElem_zero, List.getElem_ofFn]; exact congrArg some hp0
  let cs := parseRevBlocks 0 xs
  have hflat : xs = flattenRevBlocks cs := flattenRevBlocks_parseRevBlocks 0 xs (Or.inr hxs_last)
  have hfall_cnt : p.fallCount = t := by
    have hmul := p.mul_add_one_fallCount_eq; change (m + 1) * p.fallCount = t * (m + 1) at hmul
    nlinarith
  have hrise_cnt : p.riseCount = t * m := by
    have htot := p.riseCount_add_fallCount; rw [hfall_cnt] at htot; nlinarith
  have hcs_len : cs.length = t * m := by
    rw [← count_rise_flattenRevBlocks cs, ← hflat,
      show xs = (List.ofFn p.steps).reverse from rfl, List.count_reverse,
      count_ofFn_eq_card, ← GenDyckPath.riseCount_def, hrise_cnt]
  have hcs_sum : cs.sum = t := by
    rw [← count_fall_flattenRevBlocks cs, ← hflat,
      show xs = (List.ofFn p.steps).reverse from rfl, List.count_reverse,
      count_ofFn_eq_card, ← GenDyckPath.fallCount_def, hfall_cnt]
  refine ⟨hflat, hcs_len, hcs_sum, mem_parseRevBlocks_le_of_hasMaxFallRun 0 xs ?_⟩
  rw [List.replicate_zero, List.nil_append]
  refine hasMaxFallRun_reverse.mpr fun a b hab hbs hfall ↦ ?_
  rw [List.length_ofFn] at hbs
  exact hp a b hab hbs fun i hi1 hi2 ↦ by simpa using hfall i.val (by simp) hi1 hi2

private theorem lukasiewicz_cs_spec {m d t : ℕ} (hm : 1 ≤ m)
    (q : { q : LukasiewiczPath (t * m) //
      ∀ r : Fin (t * m), ∃ i ≤ d, q.steps r = (i * m : ℤ) - 1 }) :
    let c : Fin (t * m) → ℕ := fun r ↦ (q.val.steps r + 1).toNat / m
    (List.ofFn c).sum = t ∧ ∀ r : Fin (t * m), c r ≤ d ∧ ((c r : ℤ) * m - 1) = q.val.steps r := by
  let c : Fin (t * m) → ℕ := fun r ↦ (q.val.steps r + 1).toNat / m
  have hc_spec : ∀ r : Fin (t * m), c r ≤ d ∧ ((c r : ℤ) * m - 1) = q.val.steps r := fun r ↦ by
    obtain ⟨i, hid, hi_eq⟩ := q.property r
    have hnat : (q.val.steps r + 1).toNat = i * m := by rw [hi_eq]; omega
    have hdiv : c r = i := by dsimp [c]; rw [hnat, Nat.mul_div_cancel i hm]
    rw [hdiv]; exact ⟨hid, hi_eq.symm⟩
  have hcs_sum : (List.ofFn c).sum = t := by
    have hsum_q : (∑ r : Fin (t * m), ((c r : ℤ) * m - 1)) = 0 := by
      simpa [fun r ↦ (hc_spec r).2] using q.val.final_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul] at hsum_q
    have hcs_z : ((List.ofFn c).sum : ℤ) = ∑ r : Fin (t * m), (c r : ℤ) := by
      rw [List.sum_ofFn, Nat.cast_sum]
    rw [← hcs_z, Nat.cast_mul] at hsum_q
    have hmul : ((List.ofFn c).sum : ℤ) * m = (t : ℤ) * m := by linarith
    exact Int.ofNat.inj (mul_right_cancel₀ (by omega : (m : ℤ) ≠ 0) hmul)
  exact ⟨hcs_sum, hc_spec⟩

private noncomputable def genDyckToLukasiewicz {m d t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (p : { p : GenDyckPath m (t * (m + 1)) 0 0 // p.IsDescentBounded d }) :
    { q : LukasiewiczPath (t * m) //
      ∀ r : Fin (t * m), ∃ i ≤ d, q.steps r = (i * m : ℤ) - 1 } :=
  let cs := parseRevBlocks 0 (List.ofFn p.val.steps).reverse
  have hspec := genDyck_parseRev_spec hm ht p.val p.property
  have hflat : (List.ofFn p.val.steps).reverse = flattenRevBlocks cs := hspec.1
  have hcs_len : cs.length = t * m := hspec.2.1
  have h0 : ∑ i : Fin (t * (m + 1)), stepDelta m (p.val.steps i) = 0 := by
    have hf := p.val.final_eq; rw [Nat.cast_zero, zero_add] at hf; exact hf
  let g : Fin (t * m) → ℤ := fun r ↦ (cs[r.val]'(hcs_len.symm ▸ r.isLt) : ℤ) * m - 1
  let q : LukasiewiczPath (t * m) :=
    { steps := g
      step_ge r := by
        have hnn : (0 : ℤ) ≤ (cs[r.val]'(hcs_len.symm ▸ r.isLt) : ℤ) * m := by positivity
        dsimp [g]; linarith
      prefix_nonneg k hk := by
        have htake_sum : (∑ r : Fin (t * m), if (r : ℕ) < k then g r else 0) =
            ((cs.take k).map (fun (c : ℕ) ↦ (c : ℤ) * m - 1)).sum := by
          rw [← sum_take_ofFn_eq g hk]; congr 1
          exact List.ext_getElem (by simp only [List.length_take, List.length_ofFn, List.length_map,
            hcs_len]) fun j hj1 hj2 ↦ by simp [g]
        rw [htake_sum, ← sum_map_revDelta_flattenRevBlocks m (cs.take k)]
        let u := (flattenRevBlocks (cs.take k)).length
        have hxs_split : (List.ofFn p.val.steps).reverse =
            flattenRevBlocks (cs.take k) ++ flattenRevBlocks (cs.drop k) := by
          rw [hflat, ← flattenRevBlocks_append, List.take_append_drop]
        have htake_xs : flattenRevBlocks (cs.take k) = (List.ofFn p.val.steps).reverse.take u := by
          conv_rhs => rw [hxs_split, List.take_append_of_le_length le_rfl, List.take_length]
        rw [htake_xs, sum_revDelta_take_reverse p.val.steps h0 u, ← p.val.prefixSum_def]
        have hp_nn := p.val.zero_le_add_prefixSum (t * (m + 1) - u); omega
      final_zero := by
        have hof : List.ofFn g = cs.map (fun (c : ℕ) ↦ (c : ℤ) * m - 1) :=
          List.ext_getElem (by simp [hcs_len]) fun j hj1 hj2 ↦ by simp [g]
        rw [← List.sum_ofFn, hof, ← sum_map_revDelta_flattenRevBlocks m cs, ← hflat,
          List.map_reverse, List.sum_reverse,
          show ((List.ofFn p.val.steps).map (revDelta m)).sum =
            -((List.ofFn p.val.steps).map (stepDelta m)).sum from by
              rw [sum_map_stepDelta_eq_neg_revDelta, neg_neg], List.map_ofFn, List.sum_ofFn,
          show ∑ i : Fin (t * (m + 1)), (stepDelta m ∘ p.val.steps) i = 0 from h0, neg_zero] }
  ⟨q, fun r ↦ ⟨cs[r.val]'(hcs_len.symm ▸ r.isLt), hspec.2.2.2 _ (List.getElem_mem _), rfl⟩⟩

private noncomputable def lukasiewiczToGenDyck {m d t : ℕ} (hm : 1 ≤ m)
    (q : { q : LukasiewiczPath (t * m) //
      ∀ r : Fin (t * m), ∃ i ≤ d, q.steps r = (i * m : ℤ) - 1 }) :
    { p : GenDyckPath m (t * (m + 1)) 0 0 // p.IsDescentBounded d } :=
  let c : Fin (t * m) → ℕ := fun r ↦ (q.val.steps r + 1).toNat / m
  have hspec := lukasiewicz_cs_spec hm q
  let cs : List ℕ := List.ofFn c
  have hcs_len : cs.length = t * m := List.length_ofFn
  let xs := flattenRevBlocks cs
  have hxs_len : xs.length = t * (m + 1) := by rw [length_flattenRevBlocks, hspec.1, hcs_len]; ring
  let ys := xs.reverse
  have hys_len : ys.length = t * (m + 1) := by simp [ys, hxs_len]
  have hxs_sum_rev : (xs.map (revDelta m)).sum = 0 := by
    rw [sum_map_revDelta_flattenRevBlocks]
    have hmap : cs.map (fun (x : ℕ) ↦ (x : ℤ) * m - 1) = List.ofFn q.val.steps :=
      List.ext_getElem (by simp [hcs_len]) fun j hj1 _ ↦ by
        have hj : j < t * m := by simp only [List.length_map, hcs_len] at hj1; exact hj1
        simp only [cs, List.getElem_map, List.getElem_ofFn]; exact (hspec.2 ⟨j, hj⟩).2
    rw [hmap, List.sum_ofFn]; exact q.val.final_zero
  have hys_sum : (ys.map (stepDelta m)).sum = 0 := by
    rw [show ys = xs.reverse from rfl, List.map_reverse, List.sum_reverse,
      sum_map_stepDelta_eq_neg_revDelta, hxs_sum_rev, neg_zero]
  let steps : Fin (t * (m + 1)) → GenDyckStep := fun i ↦ ys[i.val]'(hys_len.symm ▸ i.isLt)
  have hys_ofFn : List.ofFn steps = ys :=
    List.ext_getElem (by simp [hys_len]) fun j hj1 _ ↦ by simp [steps]
  let p : GenDyckPath m (t * (m + 1)) 0 0 :=
    { steps := steps
      prefix_nonneg k hk := by
        rw [Nat.cast_zero, zero_add]
        have htake_p : (∑ i : Fin (t * (m + 1)),
              if (i : ℕ) < k then stepDelta m (steps i) else 0) =
            ((ys.take k).map (stepDelta m)).sum := by
          rw [← sum_take_ofFn_eq (fun i ↦ stepDelta m (steps i)) hk, ← hys_ofFn, List.map_take,
            List.map_ofFn]; rfl
        have hsplit_y : ((ys.take k).map (stepDelta m)).sum +
            ((ys.drop k).map (stepDelta m)).sum = 0 := by
          rw [← List.sum_append, ← List.map_append, List.take_append_drop, hys_sum]
        have hdrop_rev : ((ys.drop k).map (stepDelta m)).sum =
            -(((xs.take (xs.length - k)).map (revDelta m)).sum) := by
          rw [← List.sum_reverse, ← List.map_reverse, show (ys.drop k).reverse =
            xs.take (xs.length - k) by simp [ys, List.drop_reverse],
            sum_map_stepDelta_eq_neg_revDelta]
        have hpref_xs := sum_map_revDelta_take_flattenRevBlocks_nonneg m cs 0 le_rfl
          (fun j hj ↦ by
            rw [zero_add]
            have hmap : (cs.take j).map (fun (x : ℕ) ↦ (x : ℤ) * m - 1) =
                (List.ofFn q.val.steps).take j :=
              List.ext_getElem (by simp [hcs_len]) fun r hr1 _ ↦ by
                have hrtm : r < t * m := by
                  simp only [List.length_map, List.length_take, hcs_len] at hr1; omega
                simp only [cs, List.getElem_map, List.getElem_take, List.getElem_ofFn]
                exact (hspec.2 ⟨r, hrtm⟩).2
            rw [hmap, sum_take_ofFn_eq _ (by omega)]; exact q.val.prefix_nonneg j (by omega))
          (xs.length - k) (Nat.sub_le _ _)
        rw [zero_add] at hpref_xs; linarith
      final_eq := by
        rw [Nat.cast_zero, zero_add, ← hys_sum, ← hys_ofFn, List.map_ofFn, List.sum_ofFn]; rfl }
  have hp_d : p.IsDescentBounded d := by
    have hrun_ys : HasMaxFallRun d ys := hasMaxFallRun_reverse.mpr
      (hasMaxFallRun_flattenRevBlocks cs fun x hx ↦ by
        obtain ⟨r, _, rfl⟩ := List.mem_ofFn.mp hx; exact (hspec.2 r).1)
    intro a b hab hbs hfall
    exact hrun_ys a b hab (by omega) fun k hk hk1 hk2 ↦ by
      simpa [p, steps] using hfall ⟨k, hys_len ▸ hk⟩ hk1 hk2
  ⟨p, hp_d⟩

private noncomputable def genDyckDescentEquivLukasiewicz {m d t : ℕ}
    (hm : 1 ≤ m) (ht : 1 ≤ t) :
    { p : GenDyckPath m (t * (m + 1)) 0 0 // p.IsDescentBounded d } ≃
      { q : LukasiewiczPath (t * m) //
        ∀ r : Fin (t * m), ∃ i ≤ d, q.steps r = (i * m : ℤ) - 1 } where
  toFun := genDyckToLukasiewicz hm ht
  invFun := lukasiewiczToGenDyck hm
  left_inv p := Subtype.ext <| by
    ext i
    have hspec := genDyck_parseRev_spec hm ht p.val p.property
    let cs := parseRevBlocks 0 (List.ofFn p.val.steps).reverse
    have hlen_cs : cs.length = t * m := hspec.2.1
    have hc_eq : (List.ofFn fun r : Fin (t * m) ↦
        ((genDyckToLukasiewicz hm ht p).val.steps r + 1).toNat / m) = cs :=
      List.ext_getElem (by simp only [List.length_ofFn, hlen_cs]) fun j hj1 _ ↦ by
        have hj : j < t * m := by simpa only [List.length_ofFn] using hj1
        have hstep_j : (genDyckToLukasiewicz hm ht p).val.steps ⟨j, hj⟩ =
            (cs[j]'(hlen_cs.symm ▸ hj) : ℤ) * m - 1 := rfl
        simp only [List.getElem_ofFn, hstep_j, Int.sub_add_cancel]
        have hto : ((cs[j]'(hlen_cs.symm ▸ hj) : ℤ) * m).toNat = cs[j] * m := by omega
        rw [hto, Nat.mul_div_cancel _ hm]
    have hstep_inv : (lukasiewiczToGenDyck hm (genDyckToLukasiewicz hm ht p)).val.steps i =
        (flattenRevBlocks (List.ofFn fun r : Fin (t * m) ↦
          ((genDyckToLukasiewicz hm ht p).val.steps r + 1).toNat / m)).reverse[i.val]'_ := rfl
    rw [hstep_inv]; simp_rw [hc_eq]
    have hrev : (flattenRevBlocks cs).reverse = List.ofFn p.val.steps := by
      rw [← hspec.1, List.reverse_reverse]
    simp_rw [hrev, List.getElem_ofFn]
  right_inv q := Subtype.ext <| by
    ext r
    have hspec := lukasiewicz_cs_spec hm q
    let c : Fin (t * m) → ℕ := fun j ↦ (q.val.steps j + 1).toNat / m
    have hxs_len : (flattenRevBlocks (List.ofFn c)).length = t * (m + 1) := by
      rw [length_flattenRevBlocks, hspec.1, List.length_ofFn]; ring
    have hof : (List.ofFn (lukasiewiczToGenDyck hm q).val.steps).reverse =
        flattenRevBlocks (List.ofFn c) := by
      have h1 : List.ofFn (lukasiewiczToGenDyck hm q).val.steps =
          (flattenRevBlocks (List.ofFn c)).reverse :=
        List.ext_getElem (by simp only [List.length_ofFn, List.length_reverse, hxs_len])
          fun j hj1 _ ↦ by rw [List.getElem_ofFn]; rfl
      rw [h1, List.reverse_reverse]
    change ((parseRevBlocks 0 (List.ofFn
        (lukasiewiczToGenDyck hm q).val.steps).reverse)[r.val]'_ : ℤ) *
      m - 1 = q.val.steps r
    simp_rw [hof, parseRevBlocks_flattenRevBlocks, List.getElem_ofFn, Fin.eta]
    exact (hspec.2 r).2

private noncomputable def descentStepWeight (m d : ℕ) (j : ℕ) : ℝ :=
  if (j + 1) % m = 0 ∧ j + 1 ≤ d * m then 1 else 0

private theorem upWeight_descentStepWeight {m d ℓ : ℕ} (hm : 1 ≤ m) (q : LukasiewiczPath ℓ) :
    q.upWeight (descentStepWeight m d) =
      if (∀ r : Fin ℓ, ∃ i ≤ d, q.steps r = (i * m : ℤ) - 1) then (1 : ℝ) else 0 := by
  classical
  rw [LukasiewiczPath.upWeight_def]
  split_ifs with hq
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hc : q.upCount j = 0
    · rw [hc, pow_zero]
    · rw [LukasiewiczPath.upCount_def, ← ne_eq, Finset.card_ne_zero] at hc
      obtain ⟨r, hr⟩ := hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨i, hid, hi_eq⟩ := hq r; have hj_eq : j + 1 = i * m := by omega
      have hfj : descentStepWeight m d j = 1 := by
        rw [descentStepWeight, ite_eq_left_iff]
        intro hnot; exact absurd ⟨by rw [hj_eq, Nat.mul_mod_left], by
          rw [hj_eq]; exact Nat.mul_le_mul_right m hid⟩ hnot
      rw [hfj, one_pow]
  · push Not at hq; obtain ⟨r, hr⟩ := hq
    have hr_ge : 0 ≤ q.steps r := by
      have hge := q.step_ge r; by_contra hlt; exact hr 0 (Nat.zero_le d) (by omega)
    let j := (q.steps r).toNat
    have hj_mem : j ∈ Finset.range ℓ := Finset.mem_range.mpr (by have := q.steps_lt_length r; omega)
    have hj_cnt : q.upCount j ≠ 0 := by
      rw [LukasiewiczPath.upCount_def, Finset.card_ne_zero]
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hj_wt : descentStepWeight m d j = 0 := by
      rw [descentStepWeight, ite_eq_right_iff]; rintro ⟨hmod, hle⟩
      have hj1 : j + 1 = ((j + 1) / m) * m :=
        (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
      have hid : (j + 1) / m ≤ d := by rw [hj1] at hle; exact Nat.le_of_mul_le_mul_right hle hm
      exact absurd (by omega) (hr ((j + 1) / m) hid)
    exact Finset.prod_eq_zero hj_mem (by rw [hj_wt, zero_pow hj_cnt])

private theorem lukasiewiczStepSeries_descentStepWeight {m d : ℕ} (hm : 1 ≤ m) :
    PowerSeries.lukasiewiczStepSeries (descentStepWeight m d) =
      ((phiPoly m d : Polynomial ℝ) : PowerSeries ℝ) := by
  ext n; cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_lukasiewiczStepSeries, Polynomial.coeff_coe, phiPoly_def,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff]; intro h; exact absurd h (by positivity)
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) hnot
  | succ j =>
    rw [PowerSeries.coeff_succ_lukasiewiczStepSeries, Polynomial.coeff_coe, phiPoly_def,
      Polynomial.finsetSum_coeff, descentStepWeight]
    split_ifs with hcond
    · let i₀ := (j + 1) / m
      have hj1 : i₀ * m = j + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hcond.1)
      have hi₀_mem : i₀ ∈ Finset.range (d + 1) := by
        rw [Finset.mem_range]
        have hle : i₀ ≤ d := Nat.le_of_mul_le_mul_right (hj1.symm ▸ hcond.2) hm; omega
      rw [Finset.sum_eq_single i₀]
      · rw [Polynomial.coeff_X_pow, eq_comm, ite_eq_left_iff]
        intro hne; exact False.elim (hne (by rw [mul_comm]; exact hj1.symm))
      · intro i _ hne; rw [Polynomial.coeff_X_pow, ite_eq_right_iff]
        intro heq; rw [← hj1, mul_comm i₀ m] at heq
        exact False.elim (hne (Nat.mul_left_cancel hm heq.symm))
      · intro hnot; exact absurd hi₀_mem hnot
    · symm; refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; rw [Polynomial.coeff_X_pow, ite_eq_right_iff]
      intro heq; exact False.elim (hcond ⟨by rw [heq, Nat.mul_mod_right], by
        rw [heq, mul_comm]; exact Nat.mul_le_mul_right m (Nat.lt_succ_iff.mp hi)⟩)

private theorem hasNonnegCoeffs_phiPoly_pow (m d k : ℕ) :
    PowerSeries.HasNonnegCoeffs ((((phiPoly m d) ^ k : Polynomial ℝ) : PowerSeries ℝ)) := by
  rw [PowerSeries.hasNonnegCoeffs_iff]; intro n; rw [Polynomial.coeff_coe]
  suffices h : ∀ (p : Polynomial ℝ), (∀ r, 0 ≤ p.coeff r) → 0 ≤ (p ^ k).coeff n by
    refine h (phiPoly m d) fun r ↦ ?_
    rw [phiPoly_def, Polynomial.finsetSum_coeff]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [Polynomial.coeff_X_pow]; split_ifs <;> [exact zero_le_one; exact le_rfl]
  intro p hp
  induction k generalizing n with
  | zero => rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> [exact zero_le_one; exact le_rfl]
  | succ k ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun ab _ ↦ mul_nonneg (ih ab.1) (hp ab.2)

/-- **Lagrange–Bürmann saddle-point bound on closed descent-bounded `m`-Dyck paths.**
When `1 ≤ m`, `1 ≤ d`, and `2 ≤ max d m`, for every `t : ℕ`,
`((genDyckFinset m (t * (m + 1)) 0 0 none (some d)).card : ℝ) ≤
  (phiPoly m d).eval (saddleTau m d) * (alphaConst m d) ^ t`. -/
theorem card_genDyckFinset_closed_descent_le {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) (t : ℕ) :
    ((genDyckFinset m (t * (m + 1)) 0 0 none (some d)).card : ℝ) ≤
      (phiPoly m d).eval (saddleTau m d) * (alphaConst m d) ^ t := by
  have hτ_pos := saddleTau_pos hm hd hmax
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rw [Nat.zero_mul]; simp only [pow_zero, mul_one]
    have hcard : (genDyckFinset m 0 0 0 none (some d)).card ≤ 1 := by
      have hsub : Subsingleton (GenDyckPath m 0 0 0) := ⟨fun p q ↦ by ext i; exact Fin.elim0 i⟩
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_le_one_iff_subsingleton]; exact hsub)
    have h1 : ((genDyckFinset m 0 0 0 none (some d)).card : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hcard
    exact h1.trans (one_le_eval_phiPoly hτ_pos.le)
  · classical
    have hequiv := genDyckDescentEquivLukasiewicz hm ht_pos (d := d)
    have hfinset_eq : (genDyckFinset m (t * (m + 1)) 0 0 none (some d)).card =
        Fintype.card { p : GenDyckPath m (t * (m + 1)) 0 0 // p.IsDescentBounded d } := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun p := ⟨p.val, (mem_genDyckFinset_iff.mp p.property).2 d rfl⟩
          invFun p := ⟨p.val, by simp [mem_genDyckFinset_iff, p.property]⟩
          left_inv _ := Subtype.ext rfl, right_inv _ := Subtype.ext rfl }
    have hcard_eq : (genDyckFinset m (t * (m + 1)) 0 0 none (some d)).card =
        Fintype.card { q : LukasiewiczPath (t * m) //
          ∀ r : Fin (t * m), ∃ i ≤ d, q.steps r = (i * m : ℤ) - 1 } :=
      hfinset_eq.trans (Fintype.card_congr hequiv)
    have hcoeff_eq : PowerSeries.coeff (t * m)
        (PowerSeries.lukasiewiczSeries (descentStepWeight m d)) =
        ((genDyckFinset m (t * (m + 1)) 0 0 none (some d)).card : ℝ) := by
      rw [PowerSeries.coeff_lukasiewiczSeries]; simp_rw [upWeight_descentStepWeight hm]
      rw [Finset.sum_boole, ← Fintype.card_subtype, hcard_eq]
    have hlb := PowerSeries.nsmul_coeff_lukasiewiczSeries (descentStepWeight m d) (t * m)
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hcoeff_eq,
      lukasiewiczStepSeries_descentStepWeight hm, ← Polynomial.coe_pow] at hlb
    have hnn := hasNonnegCoeffs_phiPoly_pow m d (t * m + 1)
    have hdisc : ((((phiPoly m d) ^ (t * m + 1) : Polynomial ℝ) : PowerSeries ℝ)).OnOpenDisc
        (saddleTau m d + 1) := PowerSeries.onOpenDisc_coe _
    have hsad := @PowerSeries.coeff_mul_pow_le_evalAt _ hnn _ _ hdisc hτ_pos.le
      (lt_add_one (saddleTau m d)) (t * m)
    rw [← hlb, PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval, Polynomial.eval_pow,
      pow_succ' ((phiPoly m d).eval (saddleTau m d)) (t * m),
      show ((phiPoly m d).eval (saddleTau m d)) ^ (t * m) =
        saddleTau m d ^ (t * m) * (alphaConst m d) ^ t from by
          rw [phiPoly_eq_tau_mul_deriv hm hd hmax, mul_pow, mul_comm t m, pow_mul, pow_mul,
            alphaConst_def]] at hsad
    have hmul_le : ((t : ℝ) * (m : ℝ) + 1) *
        ((genDyckFinset m (t * (m + 1)) 0 0 none (some d)).card : ℝ) ≤
        (phiPoly m d).eval (saddleTau m d) * (alphaConst m d) ^ t := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hτ_pos (t * m))
      calc ((t : ℝ) * (m : ℝ) + 1) *
          ((genDyckFinset m (t * (m + 1)) 0 0 none (some d)).card : ℝ) * saddleTau m d ^ (t * m)
          ≤ (phiPoly m d).eval (saddleTau m d) * (saddleTau m d ^ (t * m) * (alphaConst m d) ^ t) :=
            hsad
        _ = (phiPoly m d).eval (saddleTau m d) * (alphaConst m d) ^ t *
              saddleTau m d ^ (t * m) := by ring
    have htm1 : (1 : ℝ) ≤ (t : ℝ) * (m : ℝ) + 1 := by
      have htm_nn : (0 : ℝ) ≤ (t : ℝ) * (m : ℝ) := by positivity
      linarith
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) htm1).trans hmul_le

private theorem hasTwoPosCoeffs_phiPoly {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    PowerSeries.HasTwoPosCoeffs ((phiPoly m d : Polynomial ℝ) : PowerSeries ℝ) := by
  have hnn : PowerSeries.HasNonnegCoeffs ((phiPoly m d : Polynomial ℝ) : PowerSeries ℝ) := by
    simpa using hasNonnegCoeffs_phiPoly_pow m d 1
  rw [PowerSeries.hasTwoPosCoeffs_iff]
  refine ⟨hnn, 0, m * d, (Nat.mul_pos hm hd).ne'.symm, ?_, ?_⟩
  · rw [Polynomial.coeff_coe, phiPoly_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff]; intro h; exact absurd h (by positivity)
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h
  · rw [Polynomial.coeff_coe, phiPoly_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · simp
    · intro i _ hid; rw [Polynomial.coeff_X_pow, ite_eq_right_iff]
      intro heq; exact False.elim (hid (Nat.mul_left_cancel hm heq.symm))
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

/-- **Strict growth-rate separation `alphaConst m d < gammaConst m`.** When `1 ≤ m`, `1 ≤ d`,
and `2 ≤ max d m`, the descent-bounded exponential base `alphaConst m d` is strictly smaller than
the unconstrained `m`-Dyck growth constant `gammaConst m`. -/
theorem alphaConst_lt_gammaConst {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) :
    alphaConst m d < gammaConst m := by
  let τ := saddleTau m d
  have hτ_pos := saddleTau_pos hm hd hmax; have hτ_le := saddleTau_le_one hm hd hmax
  let r : ℝ := (1 / ((m : ℝ) + 1)) ^ (1 / (m : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos one_pos hm1_pos) _
  have hrm : r ^ m = 1 / ((m : ℝ) + 1) := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg zero_le_one hm1_pos.le),
      one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have hr_lt_one : r < 1 := by
    have hrm_lt : r ^ m < 1 ^ m := by rw [hrm, one_pow, div_lt_one hm1_pos]; linarith
    by_contra hge; have h1r : 1 ≤ r := not_lt.mp hge
    exact absurd hrm_lt (not_lt.mpr ((pow_le_pow_left₀ zero_le_one h1r m).trans' (by simp)))
  have htwo := hasTwoPosCoeffs_phiPoly hm hd
  have hdisc : ((phiPoly m d : Polynomial ℝ) : PowerSeries ℝ).OnOpenDisc 2 :=
    PowerSeries.onOpenDisc_coe _
  have htilted : ((phiPoly m d : Polynomial ℝ) : PowerSeries ℝ).tiltedMean τ = (1 : ℕ) := by
    rw [PowerSeries.tiltedMean_def, PowerSeries.derivative_coe, PowerSeries.evalAt_coe,
      PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval, ← phiPoly_eq_tau_mul_deriv hm hd hmax,
      Nat.cast_one]
    exact div_self ((one_le_eval_phiPoly hτ_pos.le).trans_lt' zero_lt_one).ne'
  have hmin := @PowerSeries.evalAt_div_pow_le_of_tiltedMean_eq _ htwo _ hdisc 1 τ r
    ⟨hτ_pos, by linarith⟩ htilted ⟨hr_pos, by linarith⟩
  rw [PowerSeries.evalAt_coe, PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval,
    pow_one, pow_one] at hmin
  have hα_le : alphaConst m d ≤ ((phiPoly m d).eval r / r) ^ m := by
    rw [alphaConst_def, show (Polynomial.derivative (phiPoly m d)).eval τ =
        (phiPoly m d).eval τ / τ from by
      rw [phiPoly_eq_tau_mul_deriv hm hd hmax, mul_div_cancel_left₀ _ hτ_pos.ne']]
    exact pow_le_pow_left₀ (div_nonneg ((one_le_eval_phiPoly hτ_pos.le).trans' zero_le_one)
      hτ_pos.le) hmin m
  have hgeom : (phiPoly m d).eval r < 1 + 1 / (m : ℝ) := by
    rw [eval_phiPoly, show (∑ i ∈ Finset.range (d + 1), r ^ (m * i)) =
        ∑ i ∈ Finset.range (d + 1), (r ^ m) ^ i from
      Finset.sum_congr rfl fun i _ ↦ by rw [pow_mul], hrm, geom_sum_eq (by
      intro heq
      have h1 : (1 : ℝ) = (m : ℝ) + 1 := by
        calc (1 : ℝ) = 1 / ((m : ℝ) + 1) * ((m : ℝ) + 1) := by field_simp
          _ = 1 * ((m : ℝ) + 1) := by rw [heq]
          _ = (m : ℝ) + 1 := one_mul _
      linarith)]
    have hsub_pos : 0 < 1 - 1 / ((m : ℝ) + 1) := by rw [sub_pos, div_lt_one hm1_pos]; linarith
    have hnum_lt : 1 - (1 / ((m : ℝ) + 1)) ^ (d + 1) < 1 := by
      have : 0 < (1 / ((m : ℝ) + 1)) ^ (d + 1) := pow_pos (div_pos one_pos hm1_pos) (d + 1)
      linarith
    rw [show ((1 / ((m : ℝ) + 1)) ^ (d + 1) - 1) / (1 / ((m : ℝ) + 1) - 1) =
        (1 - (1 / ((m : ℝ) + 1)) ^ (d + 1)) / (1 - 1 / ((m : ℝ) + 1)) from by
      rw [← neg_div_neg_eq]; ring_nf]
    calc (1 - (1 / ((m : ℝ) + 1)) ^ (d + 1)) / (1 - 1 / ((m : ℝ) + 1))
        < 1 / (1 - 1 / ((m : ℝ) + 1)) := div_lt_div_of_pos_right hnum_lt hsub_pos
      _ = 1 + 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
  have hpow_lt : ((phiPoly m d).eval r / r) ^ m < gammaConst m := by
    rw [div_pow, hrm, div_div_eq_mul_div, div_one, mul_comm, gammaConst_def]
    refine mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hgeom ?_ (by omega)) hm1_pos
    exact (one_le_eval_phiPoly hr_pos.le).trans' zero_le_one
  exact hα_le.trans_lt hpow_lt

/-- Strict comparison between the unconstrained `m`-Dyck growth constant and `(m + 1) * exp 1`:
`gammaConst m < (m + 1) * Real.exp 1` for all `1 ≤ m`. -/
theorem gammaConst_lt_mul_exp {m : ℕ} (hm : 1 ≤ m) :
    gammaConst m < (m + 1 : ℝ) * Real.exp 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlt : 1 + 1 / (m : ℝ) < Real.exp (1 / (m : ℝ)) := by
    rw [add_comm]; exact Real.add_one_lt_exp (one_div_ne_zero hm_pos.ne')
  have hpow : (1 + 1 / (m : ℝ)) ^ m < Real.exp 1 := calc
    (1 + 1 / (m : ℝ)) ^ m < (Real.exp (1 / (m : ℝ))) ^ m :=
      pow_lt_pow_left₀ hlt (by positivity) (by omega)
    _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_natCast_mul m (1 / (m : ℝ))).symm
    _ = Real.exp 1 := by rw [mul_one_div_cancel hm_pos.ne']
  rw [gammaConst_def]; exact mul_lt_mul_of_pos_left hpow (by positivity)

end LukasiewiczBijectionAndBound

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete non-vacuity and separation witness at `m = 1, d = 2`: `saddleTau 1 2 = 1`,
`alphaConst 1 2 = 3`, `gammaConst 1 = 4`, and `alphaConst 1 2 < gammaConst 1`. -/
theorem genDyckDescent_witness_one_two :
    saddleTau 1 2 = 1 ∧ alphaConst 1 2 = 3 ∧ gammaConst 1 = 4 ∧
      alphaConst 1 2 < gammaConst 1 := by
  have hτ : saddleTau 1 2 = 1 := by
    rw [saddleTau_eq_iff (by omega) (by omega) (by decide)]
    refine ⟨zero_lt_one, ?_⟩
    rw [eval_phiPoly, eval_derivative_phiPoly]; simp [Finset.sum_range_succ]; norm_num
  have hα : alphaConst 1 2 = 3 := by
    rw [alphaConst_def, hτ, eval_derivative_phiPoly]; simp [Finset.sum_range_succ]; norm_num
  have hγ : gammaConst 1 = 4 := by rw [gammaConst_def]; norm_num
  exact ⟨hτ, hα, hγ, by linarith⟩

/-- Separation witness: for every `m` and `1 ≤ d`, closed `m`-Dyck paths of length
`(d + 1) * (m + 1)` contain strictly fewer `d`-descent-bounded paths than unconstrained closed
paths. -/
theorem card_genDyckFinset_descent_lt_unbounded {m d : ℕ} (hd : 1 ≤ d) :
    (genDyckFinset m ((d + 1) * (m + 1)) 0 0 none (some d)).card <
      (genDyckFinset m ((d + 1) * (m + 1)) 0 0 none none).card := by
  refine Finset.card_lt_card ⟨fun _ _ ↦ by simp, fun hsub ↦ ?_⟩
  let arch : GenDyckPath m ((d + 1) * (m + 1)) 0 0 :=
    (((GenDyckPath.repeatRise m 0 (m * (d + 1))).cast rfl rfl (Nat.zero_add _)).append
      ((GenDyckPath.repeatFall m (m * (d + 1)) (d + 1) (by rw [mul_comm])).cast
        rfl rfl (Nat.sub_eq_zero_of_le (by rw [mul_comm])))).cast (by ring) rfl rfl
  have hmem : arch ∈ genDyckFinset m ((d + 1) * (m + 1)) 0 0 none none := by simp
  have hnot : arch ∉ genDyckFinset m ((d + 1) * (m + 1)) 0 0 none (some d) := by
    rw [mem_genDyckFinset_iff]; intro hbd
    have hrun := (hbd.2 d rfl) (m * (d + 1)) ((d + 1) * (m + 1)) (by nlinarith) le_rfl
      fun i hi1 hi2 ↦ by
        have hmul_eq : m * (d + 1) + (d + 1) = (d + 1) * (m + 1) := by ring
        have hi_lt : i.val < m * (d + 1) + (d + 1) := by nlinarith
        have hstep : arch.steps i = (((GenDyckPath.repeatRise m 0 (m * (d + 1))).cast rfl rfl
              (Nat.zero_add _)).append
            ((GenDyckPath.repeatFall m (m * (d + 1)) (d + 1) (by rw [mul_comm])).cast
              rfl rfl (Nat.sub_eq_zero_of_le (by rw [mul_comm])))).steps (i.cast hmul_eq.symm) :=
          GenDyckPath.steps_cast _ _ _ _ _
        rw [hstep, show i.cast hmul_eq.symm =
            Fin.natAdd (m * (d + 1)) ⟨i.val - m * (d + 1), by omega⟩ from
          Fin.ext (by simp; omega), GenDyckPath.steps_append_natAdd, GenDyckPath.steps_cast,
          GenDyckPath.steps_repeatFall]
    have : (d + 1) * (m + 1) - m * (d + 1) = d + 1 := by
      have : (d + 1) * (m + 1) = m * (d + 1) + (d + 1) := by ring
      omega
    omega
  exact hnot (hsub hmem)

end Witnesses

end Combinatorics

