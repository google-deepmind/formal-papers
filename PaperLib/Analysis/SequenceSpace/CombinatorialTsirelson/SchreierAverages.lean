module

public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.SchreierFamily
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.RegularFamily
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.PNat.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Repeated Convex Averages on Higher-Order Schreier Families

This module constructs finitely supported probability measures (repeated convex averages) on
strictly increasing subsequences of $\mathbb{N}_+$ that assign arbitrarily small total weight to
every set in a higher-order Schreier family $\mathcal{S}_\alpha$ ($\alpha < \omega_1$) whose
minimum lies below a prescribed threshold $B \in \mathbb{N}_+$.

## Main declarations

* `PaperLib.CombinatorialTsirelson.exists_schreier_weighted_approx_on_seq`:
  given a nested fundamental-sequence system `sys` below $\omega_1$, a strictly increasing
  sequence `tq : ℕ+ → ℕ+`, a countable ordinal $\alpha < \omega_1$, a threshold
  $B \in \mathbb{N}_+$, and $\varepsilon > 0$, produces a nonempty finite subset
  $T \subseteq \mathrm{range}(\mathrm{tq})$ and a probability weight
  $v \colon \mathbb{N}_+ \to \mathbb{R}_{\ge 0}$ supported on $T$ such that
  $\sum_{x \in F} v(x) \le \varepsilon$ for every $F \in \mathcal{S}_\alpha$ containing an
  element $b \le B$.
* `PaperLib.CombinatorialTsirelson.exists_schreier_weighted_approx`:
  specialization of `PaperLib.CombinatorialTsirelson.exists_schreier_weighted_approx_on_seq` to the
  identity sequence `id : ℕ+ → ℕ+`.

## References

* S. A. Argyros and A. Tolias, *Methods in the theory of hereditarily indecomposable Banach
  spaces*, Mem. Amer. Math. Soc. 170 (2004), no. 806, DOI `10.1090/memo/0806`.
* S. A. Argyros and R. G. Haydon, *A hereditarily indecomposable $\mathcal{L}_\infty$-space that
  solves the scalar-plus-compact problem*, Acta Math. 206 (2011), no. 1, 1–54,
  DOI `10.1007/s11511-011-0058-y`.
* P. G. Casazza and T. J. Shura, *Tsirelson's Space*, Lecture Notes in Mathematics 1363,
  Springer, 1989, DOI `10.1007/bfb0085267`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics 233, Springer, 2016, DOI `10.1007/978-3-319-31557-7`.
* Natalia Maślany, *Isometries of combinatorial Tsirelson spaces*, arXiv:2209.00113 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped BigOperators Ordinal

namespace PaperLib.CombinatorialTsirelson

private lemma self_le_of_strictMono_pnat {tq : ℕ+ → ℕ+} (htq : StrictMono tq) (s : ℕ+) :
    s ≤ tq s := by
  obtain ⟨n, hn⟩ := s
  induction n with
  | zero => omega
  | succ m ihm =>
    cases m with
    | zero => exact (tq 1).pos
    | succ m' =>
      have hlt : (tq ⟨m' + 1, by omega⟩ : ℕ) < (tq ⟨m' + 2, hn⟩ : ℕ) :=
        htq (Subtype.mk_lt_mk.mpr (by omega))
      have h1 : m' + 1 ≤ (tq ⟨m' + 1, by omega⟩ : ℕ) := ihm (by omega)
      exact Subtype.mk_le_mk.mpr (lt_of_le_of_lt h1 hlt)

private lemma disjoint_of_lt {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    {T : ι → Finset α} (h : ∀ {i j}, i < j → ∀ a ∈ T i, ∀ b ∈ T j, a < b)
    {i j : ι} (hij : i ≠ j) : Disjoint (T i) (T j) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact lt_irrefl a (h hlt a ha a hb)
  · exact lt_irrefl a (h hgt a hb a ha)

private lemma biUnion_convex_props {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (T : ι → Finset α) (c : ι → ℝ) (v : ι → α → ℝ)
    (hT_disj : ∀ {i j}, i ≠ j → Disjoint (T i) (T j))
    (hv_not : ∀ i ∈ I, ∀ x ∉ T i, v i x = 0)
    (hv_sum : ∀ i ∈ I, ∑ x ∈ T i, v i x = 1)
    (hc_sum : ∑ i ∈ I, c i = 1) :
    (∀ x ∉ I.biUnion T, (∑ i ∈ I, c i * v i x) = 0) ∧
    (∑ x ∈ I.biUnion T, ∑ i ∈ I, c i * v i x) = 1 := by
  classical
  refine ⟨fun x hx ↦ Finset.sum_eq_zero fun i hi ↦ ?_, ?_⟩
  · rw [hv_not i hi x fun hxT ↦ hx (Finset.mem_biUnion.mpr ⟨i, hi, hxT⟩), mul_zero]
  · rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦ hT_disj hne)]
    have hinner : ∀ i ∈ I, ∑ x ∈ T i, ∑ j ∈ I, c j * v j x = c i := by
      intro i hi
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · rw [← Finset.mul_sum, hv_sum i hi, mul_one]
      · intro j hj hji
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hv_not j hj x (Finset.disjoint_left.mp (hT_disj hji.symm) hx), mul_zero]
      · intro hnot; exact absurd hi hnot
    rw [Finset.sum_congr rfl hinner, hc_sum]

private structure WeightedApprox (sys : Ordinal.{0} → ℕ+ → Ordinal.{0})
    (tq : ℕ+ → ℕ+) (β : Ordinal.{0}) (ε' : ℝ) where
  L_cur : ℕ+
  B_cur : ℕ+
  T : Finset ℕ+
  v : ℕ+ → ℝ
  nonempty : T.Nonempty
  in_range : ∀ y ∈ T, ∃ s : ℕ+, tq s = y
  gt_L : ∀ y ∈ T, L_cur < y
  notMem_zero : ∀ y ∉ T, v y = 0
  nonneg : ∀ y, 0 ≤ v y
  sum_eq_one : ∑ y ∈ T, v y = 1
  bound : ∀ F' ∈ schreierFamily sys β, (∃ b ∈ F', b ≤ B_cur) → ∑ y ∈ F', v y ≤ ε'

private lemma exists_schreier_weighted_approx_aux {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsNestedFundamentalSeqSystem sys) (tq : ℕ+ → ℕ+) (htq : StrictMono tq)
    {α : Ordinal.{0}} (hα : α < ω₁) (L B : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset ℕ+) (v : ℕ+ → ℝ),
      T.Nonempty ∧ (∀ x ∈ T, ∃ s : ℕ+, tq s = x) ∧ (∀ x ∈ T, L < x) ∧
      (∀ x ∉ T, v x = 0) ∧ (∀ x, 0 ≤ v x) ∧ ∑ x ∈ T, v x = 1 ∧
      ∀ F ∈ schreierFamily sys α, (∃ b ∈ F, b ≤ B) → ∑ x ∈ F, v x ≤ ε := by
  have hfs := hsys.isFundamentalSeqSystem
  induction α using Ordinal.limitRecOn generalizing L B ε with
  | zero =>
    let d : ℕ := max 1 (Nat.ceil (1 / ε))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hinvd : 1 / (d : ℝ) ≤ ε := by
      have hceil : 1 / ε ≤ (d : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
      rw [div_le_iff₀ hd_pos]; rw [div_le_iff₀ hε] at hceil; linarith
    let idx_inc : ℕ → ℕ+ := fun k ↦ ⟨(L : ℕ) + 1 + k, by omega⟩
    let f_inc : ℕ → ℕ+ := fun k ↦ tq (idx_inc k)
    let T : Finset ℕ+ := (Finset.range d).image f_inc
    let v : ℕ+ → ℝ := fun x ↦ if x ∈ T then 1 / (d : ℝ) else 0
    have hf_inj : Function.Injective f_inc := fun a b hab ↦ by
      have hidx : idx_inc a = idx_inc b := htq.injective hab
      have := congrArg Subtype.val hidx
      dsimp only [idx_inc] at this
      omega
    have hTcard : T.card = d := by
      dsimp only [T]
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
    refine ⟨T, v,
      ⟨f_inc 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (le_max_left 1 _), rfl⟩⟩,
      fun x hx ↦ ?_,
      fun x hx ↦ ?_,
      fun x hx ↦ ite_eq_right hx,
      fun x ↦ by dsimp only [v]; split_ifs <;> positivity, ?_, ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact ⟨idx_inc k, rfl⟩
    · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      have hlt_L : L < idx_inc k := Subtype.mk_lt_mk.mpr <| by
        change (L : ℕ) < (L : ℕ) + 1 + k; omega
      exact lt_of_lt_of_le hlt_L (self_le_of_strictMono_pnat htq _)
    · dsimp only [v]
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, hTcard]
      field_simp [ne_of_gt hd_pos]
    · intro F hF _
      rw [schreierFamily_zero, mem_boundedCardFamily_iff] at hF
      have hFcard : (F.card : ℝ) ≤ 1 := by exact_mod_cast hF
      calc
        ∑ x ∈ F, v x ≤ ∑ _x ∈ F, (1 / (d : ℝ)) :=
          Finset.sum_le_sum fun x _ ↦ by
            dsimp only [v]; split_ifs
            · exact le_rfl
            · positivity
        _ = (F.card : ℝ) * (1 / (d : ℝ)) := by simp
        _ ≤ 1 * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_right hFcard (by positivity)
        _ ≤ ε := by linarith
  | add_one β ih =>
    have hβ : β < ω₁ := (lt_add_one β).trans hα
    have hB_pos : (0 : ℝ) < ((B : ℕ) : ℝ) := Nat.cast_pos.mpr B.pos
    set ε' : ℝ := ε / (2 * ((B : ℕ) : ℝ))
    have hε' : 0 < ε' := div_pos hε (by positivity)
    let d₀ : ℕ := max 1 (Nat.ceil (2 * ((B : ℕ) : ℝ) / ε))
    let d₀_pnat : ℕ+ := ⟨d₀, le_max_left 1 _⟩
    have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
    have hinvd₀ : ((B : ℕ) : ℝ) / (d₀ : ℝ) ≤ ε / 2 := by
      have hceil : 2 * ((B : ℕ) : ℝ) / ε ≤ (d₀ : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
      rw [div_le_iff₀ hd₀_pos]; rw [div_le_iff₀ hε] at hceil; linarith
    let mkStep : ℕ+ → ℕ+ → WeightedApprox sys tq β ε' := fun L_cur B_cur ↦ by
      classical
      have hih := ih hβ L_cur B_cur hε'
      let T_w := Classical.choose hih; have hTw := Classical.choose_spec hih
      let v_w := Classical.choose hTw; have hvw := Classical.choose_spec hTw
      exact ⟨L_cur, B_cur, T_w, v_w, hvw.1, hvw.2.1, hvw.2.2.1, hvw.2.2.2.1,
        hvw.2.2.2.2.1, hvw.2.2.2.2.2.1, hvw.2.2.2.2.2.2⟩
    let seq : ℕ → WeightedApprox sys tq β ε' :=
      Nat.rec (mkStep (max (max L B) d₀_pnat) B) fun _ prev ↦
        let M_next : ℕ+ := prev.T.max' prev.nonempty + 1
        mkStep M_next M_next
    let Tr : ℕ → Finset ℕ+ := fun r ↦ (seq r).T
    let vr : ℕ → (ℕ+ → ℝ) := fun r ↦ (seq r).v
    let Br : ℕ → ℕ+ := fun r ↦ (seq r).B_cur
    have hTr_ne : ∀ r, (Tr r).Nonempty := fun r ↦ (seq r).nonempty
    have hTr0_gt_L : ∀ x ∈ Tr 0, L < x := fun x hx ↦
      lt_of_le_of_lt ((le_max_left L B).trans (le_max_left _ d₀_pnat)) ((seq 0).gt_L x hx)
    have hTr0_gt_B : ∀ x ∈ Tr 0, B < x := fun x hx ↦
      lt_of_le_of_lt ((le_max_right L B).trans (le_max_left _ d₀_pnat)) ((seq 0).gt_L x hx)
    have hTr0_gt_d₀ : ∀ x ∈ Tr 0, d₀ < (x : ℕ) := fun x hx ↦
      lt_of_le_of_lt (le_max_right (max L B) d₀_pnat) ((seq 0).gt_L x hx)
    have hTr_succ_gt : ∀ r, ∀ x ∈ Tr (r + 1), (Br (r + 1) : ℕ) < (x : ℕ) :=
      fun r x hx ↦ (seq (r + 1)).gt_L x hx
    have hBr_succ_eq : ∀ r, (Br (r + 1) : ℕ) = ((Tr r).max' (hTr_ne r) : ℕ) + 1 := fun r ↦ by
      dsimp only [Br, seq, Nat.rec_add_one, mkStep]
      rw [PNat.add_coe, PNat.one_coe]
    let ar : ℕ → ℕ+ := fun r ↦ (Tr r).min' (hTr_ne r)
    have har_mono : StrictMono ar := strictMono_nat_of_lt_succ fun r ↦ by
      have h1 : ((Tr r).min' (hTr_ne r) : ℕ) ≤ ((Tr r).max' (hTr_ne r) : ℕ) :=
        Subtype.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.max'_mem _ (hTr_ne r)))
      have h2 : (Br (r + 1) : ℕ) < ((Tr (r + 1)).min' (hTr_ne (r + 1)) : ℕ) :=
        hTr_succ_gt r _ (Finset.min'_mem _ (hTr_ne (r + 1)))
      have h3 := hBr_succ_eq r
      have h1' : ((Tr r).min' (hTr_ne r) : ℕ) < (Br (r + 1) : ℕ) := by
        rw [h3]; exact Nat.lt_succ_of_le h1
      exact Subtype.mk_lt_mk.mpr (lt_trans h1' h2)
    have hBr_mono : Monotone Br := monotone_nat_of_le_succ fun r ↦ by
      cases r with
      | zero =>
        have hgt : (B : ℕ) < ((Tr 0).max' (hTr_ne 0) : ℕ) :=
          hTr0_gt_B _ (Finset.max'_mem _ (hTr_ne 0))
        change (B : ℕ) ≤ (Br 1 : ℕ)
        exact le_of_lt (lt_of_lt_of_eq (Nat.lt_succ_of_lt hgt) (hBr_succ_eq 0).symm)
      | succ r' =>
        have hgt := hTr_succ_gt r' _ (Finset.max'_mem _ (hTr_ne (r' + 1)))
        change (Br (r' + 1) : ℕ) ≤ (Br (r' + 2) : ℕ)
        rw [hBr_succ_eq (r' + 1)]
        exact le_of_lt (Nat.lt_succ_of_lt hgt)
    have hTr_lt : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → ∀ x₁ ∈ Tr r₁, ∀ x₂ ∈ Tr r₂, x₁ < x₂ := by
      intro r₁ r₂ hlt x₁ hx₁ x₂ hx₂
      have h1 : (x₁ : ℕ) ≤ ((Tr r₁).max' (hTr_ne r₁) : ℕ) := Finset.le_max' _ x₁ hx₁
      obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r₂ = r' + 1 := ⟨r₂ - 1, by omega⟩
      have h2 : (Br (r₁ + 1) : ℕ) ≤ (Br (r' + 1) : ℕ) := hBr_mono (Nat.succ_le_of_lt hlt)
      have h3 : (Br (r' + 1) : ℕ) < (x₂ : ℕ) := hTr_succ_gt r' x₂ hx₂
      have h4 := hBr_succ_eq r₁
      have h1' : (x₁ : ℕ) < (Br (r₁ + 1) : ℕ) := by rw [h4]; exact Nat.lt_succ_of_le h1
      exact Subtype.mk_lt_mk.mpr (lt_trans (lt_of_lt_of_le h1' h2) h3)
    have hTr_disj : ∀ {r₁ r₂ : ℕ}, r₁ ≠ r₂ → Disjoint (Tr r₁) (Tr r₂) := disjoint_of_lt hTr_lt
    let ar_pnat : ℕ+ → ℕ+ := fun s ↦ ar ((s : ℕ) - 1)
    have har_pnat_mono : StrictMono ar_pnat := fun s₁ s₂ hs ↦ har_mono <| by
      have := s₁.pos; have : (s₁ : ℕ) < (s₂ : ℕ) := hs; omega
    obtain ⟨d_pnat, hd_max, _⟩ := existsUnique_isMaximal_initial_schreierFamily hfs hα har_pnat_mono
    have hd_ge_a0 : ar_pnat 1 ≤ d_pnat := apply_one_le_of_isMaximal_initial_schreierFamily hfs
      (le_add_of_nonneg_left zero_le) hα har_pnat_mono hd_max
    let d : ℕ := (d_pnat : ℕ)
    have hd_ge_d0 : d₀ ≤ d := by
      have h1 : ((Tr 0).min' (hTr_ne 0) : ℕ) ≤ d := hd_ge_a0
      have h2 := hTr0_gt_d₀ _ (Finset.min'_mem _ (hTr_ne 0))
      omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    let T : Finset ℕ+ := (Finset.range d).biUnion Tr
    let v : ℕ+ → ℝ := fun x ↦ ∑ r ∈ Finset.range d, (1 / (d : ℝ)) * vr r x
    have hc_sum : ∑ _r ∈ Finset.range d, (1 / (d : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [ne_of_gt hd_pos]
    obtain ⟨hv_not, hv_sum⟩ := biUnion_convex_props (Finset.range d) Tr
      (fun _ ↦ 1 / (d : ℝ)) vr hTr_disj (fun r _ ↦ (seq r).notMem_zero)
      (fun r _ ↦ (seq r).sum_eq_one) hc_sum
    obtain ⟨x₀, hx₀⟩ := hTr_ne 0
    refine ⟨T, v, ⟨x₀, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), hx₀⟩⟩,
      fun x hx ↦ ?_,
      fun x hx ↦ ?_,
      hv_not, fun x ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) ((seq r).nonneg x),
      hv_sum, ?_⟩
    · rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
      exact (seq r).in_range x hxr
    · rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact hTr0_gt_L x hxr
      · exact lt_trans (hTr0_gt_L x₀ hx₀) (hTr_lt hrpos x₀ hx₀ x hxr)
    · intro F hF ⟨b, hbF, hbB⟩
      rw [schreierFamily_add_one, mem_schreierSucc_iff] at hF
      rcases hF with rfl | ⟨k, G, hk1, hGne, hGmem, hGlow, hGlt, hU⟩
      · simp [le_of_lt hε]
      · rcases Finset.mem_biUnion.mp (hU ▸ hbF) with ⟨s₀, _, hbs₀⟩
        have hk_le_b : k ≤ (b : ℕ) := by
          rcases Nat.eq_zero_or_pos s₀.val with hs0 | hspos
          · exact hGlow b ((Fin.ext hs0 : s₀ = ⟨0, hk1⟩) ▸ hbs₀)
          · obtain ⟨b₀, hb₀⟩ := hGne ⟨0, hk1⟩
            have hlt : (b₀ : ℕ) < (b : ℕ) :=
              (finsetLt_iff.mp (hGlt (Fin.mk_lt_mk.mpr hspos))) b₀ hb₀ b hbs₀
            have h1 := hGlow b₀ hb₀; omega
        have hk_le_B : k ≤ (B : ℕ) := le_trans hk_le_b hbB
        have hGs_bound : ∀ s : Fin k, ∑ x ∈ G s, v x ≤ 1 / (d : ℝ) + ε' := by
          intro s
          let Rs : Finset ℕ := (Finset.range d).filter fun r ↦ (G s ∩ Tr r).Nonempty
          by_cases hRs_empty : Rs = ∅
          · have h0 : ∑ x ∈ G s, v x = 0 := Finset.sum_eq_zero fun x hxGs ↦
              Finset.sum_eq_zero fun r hr ↦ by
                dsimp only [vr]
                rw [(seq r).notMem_zero x fun hxTr ↦ by
                  have hr_Rs : r ∈ Rs := Finset.mem_filter.mpr
                    ⟨hr, ⟨x, Finset.mem_inter.mpr ⟨hxGs, hxTr⟩⟩⟩
                  rw [hRs_empty] at hr_Rs; exact Finset.notMem_empty r hr_Rs, mul_zero]
            rw [h0]; positivity
          · have hRs_ne : Rs.Nonempty := Finset.ne_empty_iff_nonempty.mp hRs_empty
            let r₀ : ℕ := Rs.min' hRs_ne
            have hr₀_mem : r₀ ∈ Rs := Finset.min'_mem Rs hRs_ne
            rcases Finset.mem_filter.mp hr₀_mem with ⟨_, x₀, hx₀⟩
            rcases Finset.mem_inter.mp hx₀ with ⟨hx₀_Gs, hx₀_Tr₀⟩
            dsimp only [v]
            rw [Finset.sum_comm]
            have hbound_r : ∀ r ∈ Finset.range d,
                ∑ x ∈ G s, (1 / (d : ℝ)) * vr r x ≤
                  (1 / (d : ℝ)) * ((if r = r₀ then 1 else 0) + ε') := by
              intro r hr
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases lt_trichotomy r r₀ with hlt_r | rfl | hgt_r
              · rw [ite_eq_right (ne_of_lt hlt_r), zero_add]
                have h0 : ∑ x ∈ G s, vr r x = 0 := Finset.sum_eq_zero fun x hxGs ↦
                  (seq r).notMem_zero x fun hxTr ↦ not_lt_of_ge (Finset.min'_le Rs r
                    (Finset.mem_filter.mpr ⟨hr, ⟨x, Finset.mem_inter.mpr ⟨hxGs, hxTr⟩⟩⟩)) hlt_r
                rw [h0]; exact le_of_lt hε'
              · rw [ite_eq_left rfl]
                have hsum_le1 : ∑ x ∈ G s, vr r₀ x ≤ 1 := by
                  calc
                    ∑ x ∈ G s, vr r₀ x ≤ ∑ x ∈ G s ∪ Tr r₀, vr r₀ x :=
                      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                        fun x _ _ ↦ (seq r₀).nonneg x
                    _ = ∑ x ∈ Tr r₀, vr r₀ x :=
                      (Finset.sum_subset Finset.subset_union_right
                        fun x _ hx ↦ (seq r₀).notMem_zero x hx).symm
                    _ = 1 := (seq r₀).sum_eq_one
                linarith
              · rw [ite_eq_right (ne_of_gt hgt_r), zero_add]
                have hx₀_le_Br : x₀ ≤ Br r := by
                  have h1 : x₀ ≤ Br (r₀ + 1) := le_trans (Finset.le_max' _ x₀ hx₀_Tr₀)
                    (le_of_lt (PNat.lt_succ_self _))
                  exact le_trans h1 (hBr_mono (Nat.succ_le_of_lt hgt_r))
                exact (seq r).bound (G s) (hGmem s) ⟨x₀, hx₀_Gs, hx₀_le_Br⟩
            calc
              ∑ r ∈ Finset.range d, ∑ x ∈ G s, (1 / (d : ℝ)) * vr r x
                ≤ ∑ r ∈ Finset.range d, (1 / (d : ℝ)) * ((if r = r₀ then 1 else 0) + ε') :=
                  Finset.sum_le_sum hbound_r
              _ = (1 / (d : ℝ)) * ((∑ r ∈ Finset.range d, if r = r₀ then 1 else 0) +
                    ∑ _r ∈ Finset.range d, ε') := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
              _ = (1 / (d : ℝ)) * (1 + (d : ℝ) * ε') := by
                  simp [Finset.sum_ite_eq' (Finset.range d) r₀, (Finset.mem_filter.mp hr₀_mem).1]
              _ = 1 / (d : ℝ) + ε' := by field_simp [ne_of_gt hd_pos]
        calc
          ∑ x ∈ F, v x = ∑ x ∈ Finset.univ.biUnion G, v x := by rw [hU]
          _ = ∑ s : Fin k, ∑ x ∈ G s, v x := Finset.sum_biUnion fun _ _ _ _ hij ↦
            disjoint_of_lt (fun hlt a ha b hb ↦ (finsetLt_iff.mp (hGlt hlt)) a ha b hb) hij
          _ ≤ ∑ _s : Fin k, (1 / (d : ℝ) + ε') := Finset.sum_le_sum fun s _ ↦ hGs_bound s
          _ = (k : ℝ) * (1 / (d : ℝ) + ε') := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ ≤ ((B : ℕ) : ℝ) * (1 / (d : ℝ) + ε') :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le_B) (by positivity)
          _ ≤ ((B : ℕ) : ℝ) / (d₀ : ℝ) + ((B : ℕ) : ℝ) * ε' := by
            rw [mul_add, mul_one_div]
            have hdiv := div_le_div_of_nonneg_left (a := ((B : ℕ) : ℝ)) (by positivity) hd₀_pos
              (Nat.cast_le.mpr hd_ge_d0)
            linarith
          _ ≤ ε / 2 + ε / 2 := by
            have h2 : ((B : ℕ) : ℝ) * ε' = ε / 2 := by
              dsimp only [ε']; field_simp [ne_of_gt hB_pos]
            linarith
          _ = ε := add_halves ε
  | limit γ hlim ih =>
    obtain ⟨T, v, hTne, hT_range, hT_gt_L, hv_notMem, hv_nonneg, hv_sum, hv_bound⟩ :=
      ih (sys γ B) (hfs.lt_self hlim hα B) (hfs.lt_omega_one hlim hα B) L B hε
    refine ⟨T, v, hTne, hT_range, hT_gt_L, hv_notMem, hv_nonneg, hv_sum,
      fun F hF ⟨b, hbF, hbB⟩ ↦ ?_⟩
    rw [schreierFamily_limit hfs hlim hα, mem_schreierLimit_iff] at hF
    rcases hF with rfl | ⟨n, hn_mem, hn_low⟩
    · simp [le_of_lt hε]
    · have hn_le_B : n ≤ B := Subtype.mk_le_mk.mpr
        (le_trans ((natLeFinset_iff.mp hn_low) b hbF) hbB)
      exact hv_bound F (schreierFamily_seq_mono_of_isNested hsys hlim hα hn_le_B hn_mem)
        ⟨b, hbF, hbB⟩

/-- Given a nested fundamental-sequence system `sys` below $\omega_1$, a strictly increasing
sequence `tq : ℕ+ → ℕ+`, a countable ordinal $\alpha < \omega_1$, a lower bound
$B \in \mathbb{N}_+$, and $\varepsilon > 0$, there exist a nonempty finite subset
$T \subseteq \mathrm{range}(\mathrm{tq})$ and a probability weight
$v \colon \mathbb{N}_+ \to \mathbb{R}_{\ge 0}$ supported on $T$ such that
$\sum_{x \in F} v(x) \le \varepsilon$ for every $F \in \mathcal{S}_\alpha$ having an element
$b \le B$. -/
theorem exists_schreier_weighted_approx_on_seq {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsNestedFundamentalSeqSystem sys) (tq : ℕ+ → ℕ+) (htq : StrictMono tq)
    {α : Ordinal.{0}} (hα : α < ω₁) (B : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset ℕ+) (v : ℕ+ → ℝ),
      T.Nonempty ∧ (∀ x ∈ T, ∃ s : ℕ+, tq s = x) ∧ (∀ x ∈ T, B < x) ∧
      (∀ x ∉ T, v x = 0) ∧ (∀ x, 0 ≤ v x) ∧ ∑ x ∈ T, v x = 1 ∧
      ∀ F ∈ schreierFamily sys α, (∃ b ∈ F, b ≤ B) → ∑ x ∈ F, v x ≤ ε := by
  obtain ⟨T, v, hTne, hTrange, hTgt, hv0, hvnn, hvsum, hvbnd⟩ :=
    exists_schreier_weighted_approx_aux hsys tq htq hα B B hε
  exact ⟨T, v, hTne, hTrange, hTgt, hv0, hvnn, hvsum, hvbnd⟩

/-- Specialization of `exists_schreier_weighted_approx_on_seq` to the identity sequence on
$\mathbb{N}_+$. -/
theorem exists_schreier_weighted_approx {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsNestedFundamentalSeqSystem sys) {α : Ordinal.{0}} (hα : α < ω₁)
    (B : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset ℕ+) (v : ℕ+ → ℝ),
      T.Nonempty ∧ (∀ x ∈ T, B < x) ∧ (∀ x ∉ T, v x = 0) ∧
      (∀ x, 0 ≤ v x) ∧ ∑ x ∈ T, v x = 1 ∧
      ∀ F ∈ schreierFamily sys α, (∃ b ∈ F, b ≤ B) → ∑ x ∈ F, v x ≤ ε := by
  obtain ⟨T, v, hTne, _, hTgt, hv0, hvnn, hvsum, hvbnd⟩ :=
    exists_schreier_weighted_approx_on_seq hsys id strictMono_id hα B hε
  exact ⟨T, v, hTne, hTgt, hv0, hvnn, hvsum, hvbnd⟩

end PaperLib.CombinatorialTsirelson
