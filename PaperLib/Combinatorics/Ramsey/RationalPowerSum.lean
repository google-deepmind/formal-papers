module

public import PaperLib.Combinatorics.Ramsey.LeadingTermColoring
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finsupp.Basic

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monochromatic Rational Powers, Quotients, and Zero-Constant Polynomial Sums

This module proves mixed multiplicative-power and zero-constant polynomial-sum partition
regularity over `ℚ` under standard Lean axioms (`Combinatorics.exists_mono_rat_pow_and_poly_sum`),
with quotient (`Combinatorics.exists_mono_rat_inv_pow_and_poly_sum`) and arithmetic-progression
specializations (`Combinatorics.exists_mono_rat_pow_and_arithProg`,
`Combinatorics.exists_mono_rat_inv_pow_and_arithProg`), via a Hales–Jewett shift-sum lemma
(`Combinatorics.exists_mono_finsuppShift_add`) and iterated hypergraph Ramsey extraction.

## Main declarations

- `Combinatorics.finsuppShift`, `Combinatorics.finsuppShift_def`,
  `Combinatorics.finsuppShift_zero`, `Combinatorics.finsuppShift_succ`,
  `Combinatorics.finsuppShift_single`, `Combinatorics.exists_mono_finsuppShift_add`.
- `Combinatorics.exists_mono_rat_pow_and_poly_sum`,
  `Combinatorics.exists_mono_rat_inv_pow_and_poly_sum`,
  `Combinatorics.exists_mono_rat_pow_and_arithProg`,
  `Combinatorics.exists_mono_rat_inv_pow_and_arithProg`.
- `Combinatorics.exists_mono_rat_pow_add_floorParityColoring`,
  `Combinatorics.floorParityColoring_add_eval_one_ne`, `Combinatorics.not_exists_mono_rat_id`.

## References

* Rongzhong Xiao, *Monochromatic quotients, products and polynomial sums in the rationals*,
  arXiv:2212.09244 (2022) (source licensed under CC BY 4.0).
-/

public section
namespace Combinatorics

/-! ### 1. Right-shift on `ℕ →₀ ℕ` and the Hales–Jewett shift-sum lemma -/

/-- Right-shift additive monoid homomorphism on `ℕ →₀ ℕ` sending `m` to `m + 1` (`0` at `0`). -/
noncomputable def finsuppShift : (ℕ →₀ ℕ) →+ (ℕ →₀ ℕ) := Finsupp.mapDomain.addMonoidHom Nat.succ

/-- Definitional unfolding of `Combinatorics.finsuppShift`. -/
theorem finsuppShift_def : finsuppShift = Finsupp.mapDomain.addMonoidHom Nat.succ := by rfl

@[simp] theorem finsuppShift_single (m a : ℕ) :
    finsuppShift (Finsupp.single m a) = Finsupp.single (m + 1) a := Finsupp.mapDomain_single

@[simp, grind =] theorem finsuppShift_zero (w : ℕ →₀ ℕ) : finsuppShift w 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range w 0 fun ⟨k, hk⟩ ↦ Nat.succ_ne_zero k hk

@[simp, grind =] theorem finsuppShift_succ (w : ℕ →₀ ℕ) (m : ℕ) : finsuppShift w (m + 1) = w m :=
  Finsupp.mapDomain_apply_of_injective Nat.succ_injective w m

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (ℕ →₀ ℕ)) (j : ℕ) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma exists_finsuppShift_chain {κ : Type*} [Finite κ] (m : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ g : (ℕ →₀ ℕ) → κ, ∃ z : Fin m → (ℕ →₀ ℕ),
      (∀ r : Fin m, 1 ≤ z r 0) ∧ (∀ (r : Fin m) (j : ℕ), (r : ℕ) < j → z r j = 0) ∧
      (∀ (r : Fin m) (j : ℕ), z r j ≤ B) ∧ ∀ (r s : Fin m), r < s → ∀ k : ℕ, 1 ≤ k → k ≤ M →
        g (k • (z s + finsuppShift (z r))) = g (k • z s) := by
  induction m generalizing M with
  | zero => exact ⟨1, le_rfl, fun _ ↦ ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0,
      fun r ↦ r.elim0, fun r ↦ r.elim0⟩⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := Combinatorics.Line.exists_fin_mono_line (Option (Fin m)) (Fin M → κ)
    obtain ⟨B₀, _, h_ih⟩ := ih (Nat.mul_pos hM (lt_of_lt_of_le zero_lt_one (le_max_right n 1)))
    let B : ℕ := 1 + max n 1 * B₀; refine ⟨B, by omega, fun g ↦ ?_⟩
    obtain ⟨z, hz0, hz_supp, hz_le, hz_col⟩ := h_ih g
    let base : ℕ →₀ ℕ := Finsupp.single 0 1
    let ψ : Option (Fin m) → (ℕ →₀ ℕ) := fun x ↦ match x with
      | none => 0 | some r => finsuppShift (z r)
    have hψ_supp (x : Option (Fin m)) (j : ℕ) (hj : m < j) : ψ x j = 0 := by
      cases x with | none => simp [ψ] | some r =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp only [ψ, finsuppShift_succ]; exact hz_supp r j' (by omega)
    have hψ_le (x : Option (Fin m)) (j : ℕ) : ψ x j ≤ B₀ := by
      cases x with | none => simp [ψ] | some r =>
        cases j with | zero => simp [ψ] | succ j => simp [ψ, hz_le r j]
    obtain ⟨l, _, hl⟩ := hn fun w (k₀ : Fin M) ↦ g ((k₀.val + 1) • (base + ∑ i : Fin n, ψ (w i)))
    obtain ⟨a, d, hd_pos, hd_le, hsum⟩ := Combinatorics.Line.exists_sum_apply_eq_add_nsmul l ψ
    have ha_eq : a = ∑ i : Fin n, ψ (l none i) := by simpa [ψ] using (hsum none).symm
    have ha_supp (j : ℕ) (hj : m < j) : a j = 0 := by
      rw [ha_eq, finsupp_sum_apply]; exact Finset.sum_eq_zero fun i _ ↦ hψ_supp (l none i) j hj
    have ha_le (j : ℕ) : a j ≤ max n 1 * B₀ := by
      rw [ha_eq, finsupp_sum_apply]; exact (Finset.sum_le_sum fun i _ ↦ hψ_le (l none i) j).trans
        (by simpa using Nat.mul_le_mul_right B₀ (le_max_left n 1))
    let z' : Fin (m + 1) → (ℕ →₀ ℕ) := Fin.snoc (fun r ↦ d • z r) (base + a)
    refine ⟨z', fun r' ↦ Fin.lastCases ?_ (fun r ↦ ?_) r',
      fun r' j hj ↦ Fin.lastCases ?_ (fun r ↦ ?_) r' hj,
      fun r' j ↦ Fin.lastCases ?_ (fun r ↦ ?_) r',
      fun r' s' hrs k hk1 hkM ↦ Fin.lastCases ?_ (fun s ↦ ?_) s' hrs⟩
    · simp only [z', base, Fin.snoc_last, add_apply, Finsupp.single_eq_same]; omega
    · simp only [z', Fin.snoc_castSucc, smul_apply, smul_eq_mul]
      exact Nat.mul_pos hd_pos (hz0 r)
    · intro hj_last
      have hbase0 : base j = 0 := by rw [Finsupp.single_apply]; split_ifs with h <;> omega
      simp [z', hbase0, ha_supp j hj_last]
    · intro hj_cast; simp only [z', Fin.snoc_castSucc, smul_apply, smul_eq_mul]
      rw [hz_supp r j (by simpa using hj_cast), mul_zero]
    · have hbase_le : base j ≤ 1 := by rw [Finsupp.single_apply]; split_ifs with h <;> omega
      have := ha_le j; simp only [z', Fin.snoc_last, add_apply]; dsimp only [B]; omega
    · simp only [z', Fin.snoc_castSucc, smul_apply, smul_eq_mul]
      have := Nat.mul_le_mul (hd_le.trans (le_max_left n 1)) (hz_le r j); dsimp only [B]; omega
    · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun r _ ↦ ?_) r'
      have hmono := congrFun ((hl (some r)).trans (hl none).symm) ⟨k - 1, by omega⟩
      dsimp only at hmono; rw [show k - 1 + 1 = k by omega, hsum (some r), ← ha_eq] at hmono
      simpa only [z', Fin.snoc_last, Fin.snoc_castSucc, ψ, map_nsmul, add_assoc] using hmono
    · refine Fin.lastCases (fun h ↦ absurd h (not_lt_of_ge (Fin.le_last _))) (fun r hrs₀ ↦ ?_) r'
      simpa only [z', Fin.snoc_castSucc, map_nsmul, ← smul_add, ← mul_smul] using
        hz_col r s (Fin.castSucc_lt_castSucc_iff.mp hrs₀) (k * d) (Nat.mul_pos hk1 hd_pos)
          (Nat.mul_le_mul hkM (hd_le.trans (le_max_left n 1)))

/-- **Hales–Jewett shift-sum lemma**: for any finite palette `κ`, there exist uniform `R, B ≥ 1`
such that every `g : (ℕ →₀ ℕ) → κ` admits `u, v : ℕ →₀ ℕ` with `1 ≤ u 0`, `1 ≤ v 0`, support in
`{0, ..., R - 1}`, entries at most `B`, and `g u = g v = g (finsuppShift u + v)`. -/
theorem exists_mono_finsuppShift_add {κ : Type*} [Finite κ] :
    ∃ R B : ℕ, 1 ≤ R ∧ 1 ≤ B ∧ ∀ g : (ℕ →₀ ℕ) → κ, ∃ (u v : ℕ →₀ ℕ) (col : κ),
      1 ≤ u 0 ∧ 1 ≤ v 0 ∧ (∀ m, R ≤ m → u m = 0 ∧ v m = 0) ∧ (∀ m, u m ≤ B ∧ v m ≤ B) ∧
      g u = col ∧ g v = col ∧ g (finsuppShift u + v) = col := by
  obtain ⟨K, ⟨eK⟩⟩ := Finite.exists_equiv_fin κ; let R : ℕ := K + 1
  obtain ⟨B, hB, hchain⟩ := exists_finsuppShift_chain (κ := κ) R (M := 1) le_rfl
  refine ⟨R, B, by omega, hB, fun g ↦ ?_⟩; obtain ⟨z, hz0, hz_supp, hz_le, hz_col⟩ := hchain g
  obtain ⟨r₁, r₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r : Fin R ↦ eK (g (z r))) (by simp [R] : Fintype.card (Fin K) < Fintype.card (Fin R))
  obtain ⟨r, s, hrs, hgrs⟩ : ∃ r s : Fin R, r < s ∧ g (z r) = g (z s) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [⟨r₁, r₂, hlt, eK.injective heq⟩, ⟨r₂, r₁, hgt, (eK.injective heq).symm⟩]
  refine ⟨z r, z s, g (z s), hz0 r, hz0 s, fun m hm ↦ ⟨hz_supp r m (r.isLt.trans_le hm),
    hz_supp s m (s.isLt.trans_le hm)⟩, fun m ↦ ⟨hz_le r m, hz_le s m⟩, hgrs, rfl, ?_⟩
  simpa only [one_smul, add_comm] using hz_col r s hrs 1 le_rfl le_rfl

/-! ### 2. Monochromatic rational powers, quotients, and zero-constant polynomial sums -/

private lemma apply_coloring_congr {τ κ : Type*} {N : ℕ} {arity : τ → ℕ}
    (C : ∀ t : τ, {e : Finset (Fin N) // e.card = arity t} → κ) {t₁ t₂ : τ} (ht : t₁ = t₂)
    (s : Finset (Fin N)) (h₁ : s.card = arity t₁) (h₂ : s.card = arity t₂) :
    C t₁ ⟨s, h₁⟩ = C t₂ ⟨s, h₂⟩ := by subst ht; rfl

private lemma exists_orderEmb_mono_family {τ κ : Type*} [Finite τ] [Finite κ] [Nonempty κ]
    (arity : τ → ℕ) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ ∀ C : ∀ t : τ, {e : Finset (Fin N) // e.card = arity t} → κ,
      ∃ (emb : Fin L ↪o Fin N) (f : τ → κ),
        ∀ (t : τ) (e : Finset (Fin L)) (he : e.card = arity t),
          C t ⟨e.map emb.toEmbedding, (Finset.card_map _).trans he⟩ = f t := by
  obtain ⟨m, ⟨eτ⟩⟩ := Finite.exists_equiv_fin τ
  suffices hfin : ∀ (m : ℕ) (ar : Fin m → ℕ), ∃ N : ℕ, L ≤ N ∧
      ∀ C : ∀ t : Fin m, {e : Finset (Fin N) // e.card = ar t} → κ,
        ∃ (emb : Fin L ↪o Fin N) (f : Fin m → κ),
          ∀ (t : Fin m) (e : Finset (Fin L)) (he : e.card = ar t),
            C t ⟨e.map emb.toEmbedding, (Finset.card_map _).trans he⟩ = f t by
    obtain ⟨N, hLN, hN⟩ := hfin m (arity ∘ eτ.symm); refine ⟨N, hLN, fun C ↦ ?_⟩
    obtain ⟨emb, f, hf⟩ := hN (fun r ↦ C (eτ.symm r))
    refine ⟨emb, fun t ↦ f (eτ t), fun t e he ↦ ?_⟩
    have he' : e.card = arity (eτ.symm (eτ t)) := by rw [eτ.symm_apply_apply]; exact he
    exact (apply_coloring_congr C (eτ.symm_apply_apply t).symm _ _ _).trans (hf (eτ t) e he')
  intro m; induction m with
  | zero => exact fun _ ↦
      ⟨L, le_rfl, fun _ ↦ ⟨(OrderIso.refl _).toOrderEmbedding, Fin.elim0, fun t ↦ t.elim0⟩⟩
  | succ m ih =>
    intro ar; obtain ⟨N₀, hLN₀, h_ih⟩ := ih (ar ∘ Fin.castSucc)
    obtain ⟨N, hRam⟩ := Finset.exists_isHypergraphRamsey (ar (Fin.last m)) (fun _ : κ ↦ N₀)
    obtain ⟨_, hN₀N⟩ := Finset.exists_le_of_isHypergraphRamsey hRam
    refine ⟨N, hLN₀.trans hN₀N, fun C ↦ ?_⟩
    obtain ⟨col_last, S, hScard, hSmono⟩ := Finset.isHypergraphRamsey_iff.mp hRam (C (Fin.last m))
    let emb₁ : Fin N₀ ↪o Fin N := S.orderEmbOfFin hScard
    obtain ⟨emb₀, f₀, hf₀⟩ := h_ih fun t e ↦
      C t.castSucc ⟨e.val.map emb₁.toEmbedding, (Finset.card_map _).trans e.property⟩
    refine ⟨emb₀.trans emb₁, Fin.snoc f₀ col_last,
      fun t e he ↦ Fin.lastCases ?_ (fun r ↦ ?_) t he⟩
    · intro _; rw [Fin.snoc_last]; refine Finset.isUniformMono_iff.mp hSmono _ _ fun x hx ↦ ?_
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact Finset.orderEmbOfFin_mem S hScard (emb₀ y)
    · intro he_cast; rw [Fin.snoc_castSucc, ← hf₀ r e he_cast]
      exact congrArg (C r.castSucc) (Subtype.ext (Finset.map_map _ _ _).symm)

private lemma exists_orderEmb_of_filter_eq (xs ys : List ℕ) (hys : xs.filter (· ≠ 0) = ys)
    (f : Fin xs.length → ℚ) : ∃ ι : Fin ys.length ↪o Fin xs.length,
      (∏ t : Fin xs.length, f t ^ xs[t.val]) = ∏ t : Fin ys.length, f (ι t) ^ ys[t.val] := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.filter_nil] at hys; subst hys; exact ⟨(OrderIso.refl _).toOrderEmbedding, rfl⟩
  | cons a tl ih =>
    by_cases ha : a = 0
    · subst ha; rw [List.filter_cons_of_neg (by simp)] at hys
      obtain ⟨ι₀, hι₀⟩ := ih ys hys (fun t ↦ f t.succ)
      let g₀ : Fin ys.length → Fin (tl.length + 1) := fun t ↦ (ι₀ t).succ
      have hg₀ : StrictMono g₀ := fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr (ι₀.strictMono h)
      refine ⟨OrderEmbedding.ofStrictMono g₀ hg₀, ?_⟩
      change (∏ t : Fin (tl.length + 1), f t ^ (0 :: tl)[t.val]) =
        ∏ t : Fin ys.length, f (g₀ t) ^ ys[t.val]
      rw [Fin.prod_univ_succ]; simpa only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        pow_zero, one_mul, List.getElem_cons_succ, g₀] using hι₀
    · rw [List.filter_cons_of_pos (by simp [ha])] at hys; subst hys
      obtain ⟨ι₀, hι₀⟩ := ih (tl.filter (· ≠ 0)) rfl (fun t ↦ f t.succ)
      let g : Fin ((tl.filter (· ≠ 0)).length + 1) → Fin (tl.length + 1) :=
        Fin.cases 0 (fun t ↦ (ι₀ t).succ)
      have hg_mono : StrictMono g := fun i j ↦ Fin.cases
        (Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun _ _ ↦ by simp [g]) j)
        (fun _ ↦ Fin.cases (fun h ↦ absurd h (not_lt_of_ge (Fin.zero_le _)))
          (fun _ hij ↦ by simpa [g] using ι₀.strictMono (Fin.succ_lt_succ_iff.mp hij)) j) i
      refine ⟨OrderEmbedding.ofStrictMono g hg_mono, ?_⟩
      change (∏ t : Fin (tl.length + 1), f t ^ (a :: tl)[t.val]) =
        ∏ t : Fin ((tl.filter (· ≠ 0)).length + 1), f (g t) ^ (a :: tl.filter (· ≠ 0))[t.val]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; exact congrArg (f 0 ^ a * ·) hι₀

private abbrev ExpProfile (L_max E : ℕ) : Type := Σ ℓ : Fin L_max, (Fin (ℓ.val + 1) → Fin (E + 1))

private def listToProfile {L_max E : ℕ} (xs : List ℕ) (h1 : 1 ≤ xs.length)
    (h2 : xs.length ≤ L_max) (hE : ∀ a ∈ xs, a ≤ E) : ExpProfile L_max E :=
  ⟨⟨xs.length - 1, by omega⟩, fun t ↦ ⟨xs[t.val]'(by have := t.isLt; dsimp at this; omega),
    Nat.lt_succ_of_le (hE _ (List.getElem_mem _))⟩⟩

private lemma color_prod_eq_listToProfile {κ : Type*} {L_max E N : ℕ} {c : ℚ → κ}
    {u_big : Fin N → ℚ} {emb : Fin L_max ↪o Fin N} {f_col : ExpProfile L_max E → κ}
    (hf_col : ∀ (p : ExpProfile L_max E) (e : Finset (Fin L_max)) (he : e.card = p.1.val + 1),
      c (∏ t : Fin (p.1.val + 1), u_big ((e.map emb.toEmbedding).orderEmbOfFin
        ((Finset.card_map _).trans he) t) ^ (p.2 t : ℕ)) = f_col p)
    (xs : List ℕ) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ L_max) (hE : ∀ a ∈ xs, a ≤ E)
    (ι : Fin xs.length ↪o Fin L_max) :
    c (∏ t : Fin xs.length, u_big (emb (ι t)) ^ xs[t.val]) = f_col (listToProfile xs h1 h2 hE) := by
  let p : ExpProfile L_max E := listToProfile xs h1 h2 hE
  have hlen : p.1.val + 1 = xs.length := by dsimp only [p, listToProfile]; omega
  let iso : Fin (p.1.val + 1) ≃o Fin xs.length := Fin.castOrderIso hlen
  let ι' : Fin (p.1.val + 1) ↪o Fin L_max := iso.toOrderEmbedding.trans ι
  let e : Finset (Fin L_max) := Finset.univ.map ι'.toEmbedding
  have he : e.card = p.1.val + 1 := by simp [e]
  have hemb_eq : (e.map emb.toEmbedding).orderEmbOfFin ((Finset.card_map _).trans he) =
      ι'.trans emb := (Finset.orderEmbOfFin_unique' ((Finset.card_map _).trans he) fun t ↦
      Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ (Finset.mem_univ t))).symm
  rw [← hf_col p e he]; congr 1
  rw [← iso.toEquiv.prod_comp (fun s : Fin xs.length ↦ u_big (emb (ι s)) ^ xs[s.val])]
  exact Finset.prod_congr rfl fun t _ ↦ by rw [hemb_eq]; rfl

private lemma color_prod_of_filter_eq {κ : Type*} {L_max E N : ℕ} {c : ℚ → κ}
    {u_big : Fin N → ℚ} {emb : Fin L_max ↪o Fin N} {f_col : ExpProfile L_max E → κ}
    (hf_col : ∀ (p : ExpProfile L_max E) (e : Finset (Fin L_max)) (he : e.card = p.1.val + 1),
      c (∏ t : Fin (p.1.val + 1), u_big ((e.map emb.toEmbedding).orderEmbOfFin
        ((Finset.card_map _).trans he) t) ^ (p.2 t : ℕ)) = f_col p)
    {word : List (ℕ × ℕ)} (proj : ℕ × ℕ → ℕ) {target : List ℕ}
    (hflt : (word.map proj).filter (· ≠ 0) = target) (hw_le : word.length ≤ L_max)
    (h1 : 1 ≤ target.length) (h2 : target.length ≤ L_max) (hE : ∀ a ∈ target, a ≤ E) :
    c (∏ t : Fin word.length, u_big (emb (Fin.castLE hw_le t)) ^ proj word[t.val]) =
      f_col (listToProfile target h1 h2 hE) := by
  let ι_w : Fin word.length ↪o Fin L_max := Fin.castLEOrderEmb hw_le
  let e_len := Fin.castOrderIso (List.length_map (as := word) proj)
  have hmap_prod : (∏ t : Fin word.length, u_big (emb (ι_w t)) ^ proj word[t.val]) =
      ∏ t : Fin (word.map proj).length, u_big (emb (ι_w (e_len t))) ^ (word.map proj)[t.val] :=
    (Fintype.prod_equiv e_len.toEquiv _ _ fun _ ↦ by simp [e_len]).symm
  obtain ⟨ι_f, hι_f⟩ := exists_orderEmb_of_filter_eq (word.map proj) target hflt
    (fun t ↦ u_big (emb (ι_w (e_len t))))
  exact (congrArg c (hmap_prod.trans hι_f)).trans (color_prod_eq_listToProfile hf_col target h1 h2
    hE (ι_f.trans (e_len.toOrderEmbedding.trans ι_w)))

private def expList (n : ℕ) (w : ℕ →₀ ℕ) : ℕ → List ℕ
  | 0 => [] | m + 1 => List.replicate (w m) (n ^ m) ++ expList n w m

private lemma length_expList (n : ℕ) (w : ℕ →₀ ℕ) :
    ∀ K : ℕ, (expList n w K).length = ∑ m ∈ Finset.range K, w m
  | 0 => by simp [expList]
  | m + 1 => by rw [expList, List.length_append, List.length_replicate, length_expList n w m,
      Finset.sum_range_succ, add_comm]

private lemma le_of_mem_expList {n : ℕ} (hn : 1 ≤ n) (w : ℕ →₀ ℕ) :
    ∀ {K a : ℕ}, a ∈ expList n w K → a ≤ n ^ K
  | 0, _, ha => nomatch ha
  | m + 1, _, ha => by
    rcases List.mem_append.mp ha with hrep | htl
    · rw [List.eq_of_mem_replicate hrep]; exact Nat.pow_le_pow_right hn (Nat.le_succ m)
    · exact (le_of_mem_expList hn w htl).trans (Nat.pow_le_pow_right hn (Nat.le_succ m))

private def buildWord (n : ℕ) (u₀ v₀ : ℕ →₀ ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [] | 1 => List.replicate (v₀ 0) (0, 1)
  | m + 2 => List.replicate (u₀ m) (n ^ m, 0) ++ List.replicate (v₀ (m + 1)) (0, n ^ (m + 1)) ++
      buildWord n u₀ v₀ (m + 1)

private lemma filter_replicate_pos {k a : ℕ} (ha : a ≠ 0) :
    (List.replicate k a).filter (· ≠ 0) = List.replicate k a := by
  rw [List.filter_replicate]; simp [ha]

private lemma filter_replicate_zero (k : ℕ) : (List.replicate k 0).filter (· ≠ 0) = [] := by
  rw [List.filter_replicate]; simp

private lemma filter_expList {n : ℕ} (hn : 1 ≤ n) (w : ℕ →₀ ℕ) :
    ∀ K : ℕ, (expList n w K).filter (· ≠ 0) = expList n w K
  | 0 => rfl
  | m + 1 => by rw [expList, List.filter_append,
      filter_replicate_pos (Nat.pos_iff_ne_zero.mp (Nat.pow_pos hn)), filter_expList hn w m]

private lemma filter_fst_buildWord {n : ℕ} (hn : 1 ≤ n) (u₀ v₀ : ℕ →₀ ℕ) :
    ∀ K : ℕ, ((buildWord n u₀ v₀ (K + 1)).map Prod.fst).filter (· ≠ 0) = expList n u₀ K
  | 0 => by rw [buildWord, expList, List.map_replicate, filter_replicate_zero]
  | m + 1 => by
    rw [buildWord, expList, List.map_append, List.map_append, List.filter_append,
      List.filter_append, List.map_replicate, List.map_replicate,
      filter_replicate_pos (Nat.pos_iff_ne_zero.mp (Nat.pow_pos hn)), filter_replicate_zero,
      List.append_nil, filter_fst_buildWord hn u₀ v₀ m]

private lemma filter_snd_buildWord {n : ℕ} (hn : 1 ≤ n) (u₀ v₀ : ℕ →₀ ℕ) :
    ∀ K : ℕ, ((buildWord n u₀ v₀ K).map Prod.snd).filter (· ≠ 0) = expList n v₀ K
  | 0 => rfl
  | 1 => by rw [buildWord, expList, expList, List.map_replicate, filter_replicate_pos one_ne_zero,
      pow_zero, List.append_nil]
  | m + 2 => by
    rw [buildWord, expList, List.map_append, List.map_append, List.filter_append,
      List.filter_append, List.map_replicate, List.map_replicate, filter_replicate_zero,
      List.nil_append, filter_replicate_pos (Nat.pos_iff_ne_zero.mp (Nat.pow_pos hn)),
      filter_snd_buildWord hn u₀ v₀ (m + 1)]

private lemma map_combo_buildWord (n : ℕ) (u₀ v₀ : ℕ →₀ ℕ) : ∀ K : ℕ,
    (buildWord n u₀ v₀ K).map (fun p ↦ p.1 * n + p.2) = expList n (finsuppShift u₀ + v₀) K
  | 0 => rfl | 1 => by simp [buildWord, expList]
  | m + 2 => by
    rw [buildWord, expList, List.map_append, List.map_append, List.map_replicate,
      List.map_replicate, map_combo_buildWord n u₀ v₀ (m + 1)]
    simp only [add_zero, zero_mul, zero_add, ← pow_succ, add_apply, finsuppShift_succ]
    rw [← List.replicate_add]

private lemma exists_snoc_buildWord (n : ℕ) (u₀ v₀ : ℕ →₀ ℕ) (hv₀ : 1 ≤ v₀ 0) :
    ∀ K : ℕ, ∃ initWord : List (ℕ × ℕ), buildWord n u₀ v₀ (K + 1) = initWord ++ [(0, 1)]
  | 0 => ⟨List.replicate (v₀ 0 - 1) (0, 1), by
      rw [buildWord, show v₀ 0 = (v₀ 0 - 1) + 1 by omega]; exact List.replicate_succ'⟩
  | m + 1 => by
    obtain ⟨initWord, hinit⟩ := exists_snoc_buildWord n u₀ v₀ hv₀ m
    exact ⟨List.replicate (u₀ m) (n ^ m, 0) ++ List.replicate (v₀ (m + 1)) (0, n ^ (m + 1)) ++
      initWord, by rw [buildWord, hinit]; simp [List.append_assoc]⟩

private lemma mem_buildWord_bounds {n : ℕ} (hn : 1 ≤ n) (u₀ v₀ : ℕ →₀ ℕ) :
    ∀ {K : ℕ} {p : ℕ × ℕ}, p ∈ buildWord n u₀ v₀ K →
      p.1 ≤ n ^ K ∧ p.2 ≤ n ^ K ∧ p.1 * n + p.2 ≤ n ^ K
  | 0, _, hp => nomatch hp
  | 1, p, hp => by rw [buildWord] at hp; rw [List.eq_of_mem_replicate hp]; simp [hn]
  | m + 2, p, hp => by
    rw [buildWord] at hp; simp only [List.mem_append] at hp
    have h1 : n ^ m ≤ n ^ (m + 2) := Nat.pow_le_pow_right hn (by omega)
    have h2 : n ^ (m + 1) ≤ n ^ (m + 2) := Nat.pow_le_pow_right hn (by omega)
    rcases hp with (h | h) | h
    · rw [List.eq_of_mem_replicate h]; exact ⟨h1, Nat.zero_le _, by simpa [← pow_succ]⟩
    · rw [List.eq_of_mem_replicate h]; exact ⟨Nat.zero_le _, h2, by simpa⟩
    · obtain ⟨ha, hb, hc⟩ := mem_buildWord_bounds hn u₀ v₀ h
      exact ⟨ha.trans h2, hb.trans h2, hc.trans h2⟩

private def subOrderEmb {L_max N : ℕ} (emb : Fin L_max ↪o Fin N) (i : Fin L_max) :
    Fin i.val ↪ Fin (emb i).val where
  toFun j := ⟨(emb (j.castLT (j.isLt.trans i.isLt))).val, emb.lt_iff_lt.mpr j.isLt⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj (emb.injective (Fin.ext (Fin.mk.inj h))))

private lemma pull_dependsOnlyOnLeading_along_orderEmb {κ : Type*} {L_max N E M : ℕ}
    {c : ℚ → κ} {u_big : Fin N → ℚ} (emb : Fin L_max ↪o Fin N)
    (hlead_big : ∀ (I : Fin N) (e : Fin I.val → Fin (E + 1)), DependsOnlyOnLeading c (M : ℝ)
      (u_big I * ∏ k : Fin I.val, u_big (k.castLT (k.isLt.trans I.isLt)) ^ (e k : ℕ))
      (fun f : {f : Fin I.val → Fin (E + 1) // f ≠ 0} ↦
        ∏ k : Fin I.val, u_big (k.castLT (k.isLt.trans I.isLt)) ^ (f.val k : ℕ)))
    (i : Fin L_max) (e : Fin i.val → Fin (E + 1)) : DependsOnlyOnLeading c (M : ℝ)
      (u_big (emb i) * ∏ j : Fin i.val, u_big (emb (j.castLT (j.isLt.trans i.isLt))) ^ (e j : ℕ))
      (fun f : {f : Fin i.val → Fin (E + 1) // f ≠ 0} ↦
        ∏ j : Fin i.val, u_big (emb (j.castLT (j.isLt.trans i.isLt))) ^ (f.val j : ℕ)) := by
  classical
  let emb_lt := subOrderEmb emb i
  let extExp (g : Fin i.val → Fin (E + 1)) (k : Fin (emb i).val) : Fin (E + 1) :=
    if hk : ∃ j : Fin i.val, emb_lt j = k then g hk.choose else 0
  have hext_apply (g : Fin i.val → Fin (E + 1)) (j : Fin i.val) : extExp g (emb_lt j) = g j := by
    dsimp only [extExp]; split_ifs with hk
    exacts [congrArg g (emb_lt.injective hk.choose_spec), absurd ⟨j, rfl⟩ hk]
  have hprod_ext (g : Fin i.val → Fin (E + 1)) :
      (∏ k : Fin (emb i).val, u_big (k.castLT (k.isLt.trans (emb i).isLt)) ^ (extExp g k : ℕ)) =
        ∏ j : Fin i.val, u_big (emb (j.castLT (j.isLt.trans i.isLt))) ^ (g j : ℕ) := by
    have hsup : (∏ k ∈ Finset.univ.map emb_lt,
          u_big (k.castLT (k.isLt.trans (emb i).isLt)) ^ (extExp g k : ℕ)) =
        ∏ k : Fin (emb i).val, u_big (k.castLT (k.isLt.trans (emb i).isLt)) ^ (extExp g k : ℕ) :=
      Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ by
        have hnot : ¬ ∃ j : Fin i.val, emb_lt j = k := by simpa [Finset.mem_map] using hk
        simp [extExp, hnot]
    rw [← hsup, Finset.prod_map]; exact Finset.prod_congr rfl fun j _ ↦ by rw [hext_apply]; rfl
  let injTrailing (f : {f : Fin i.val → Fin (E + 1) // f ≠ 0}) :
      {f' : Fin (emb i).val → Fin (E + 1) // f' ≠ 0} :=
    ⟨extExp f.val, fun h0 ↦ f.property <| funext fun j ↦ by
      simpa [hext_apply] using congrFun h0 (emb_lt j)⟩
  have hinj : Function.Injective injTrailing := fun f₁ f₂ h ↦ Subtype.ext <| funext fun j ↦ by
    simpa [injTrailing, hext_apply] using congrFun (congrArg Subtype.val h) (emb_lt j)
  have h0 := hlead_big (emb i) (extExp e); rw [hprod_ext e] at h0
  exact h0.comp_injective injTrailing hinj (fun f ↦ (hprod_ext f.val).symm)

private lemma rat_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℚ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma rat_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℚ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by simpa using rat_prod_le_prod s (fun _ _ ↦ zero_le_one) hf

private lemma rat_single_le_prod {ι : Type*} [Fintype ι] {f : ι → ℚ} (hf : ∀ i : ι, 1 ≤ f i)
    (i₀ : ι) : f i₀ ≤ ∏ i : ι, f i := by
  classical
  rw [show f i₀ = ∏ i : ι, if i = i₀ then f i else 1 by simp]
  exact rat_prod_le_prod Finset.univ (fun i _ ↦ by split_ifs <;> linarith [hf i])
    (fun i _ ↦ by split_ifs <;> simp [hf i])

private lemma prod_word_snoc {L_max : ℕ} (v : Fin L_max → ℚ) {word initWord : List (ℕ × ℕ)}
    (hsnoc : word = initWord ++ [(0, 1)]) (hw_le : word.length ≤ L_max)
    (hinit_lt : initWord.length < L_max) (proj : ℕ × ℕ → ℕ) :
    (∏ t : Fin word.length, v (Fin.castLE hw_le t) ^ proj word[t.val]) =
      (∏ j : Fin initWord.length, v (j.castLT (j.isLt.trans (⟨initWord.length, hinit_lt⟩ :
        Fin L_max).isLt)) ^ proj initWord[j.val]) * v ⟨initWord.length, hinit_lt⟩ ^ proj
            (0, 1) := by
  have hlen : word.length = initWord.length + 1 := by rw [hsnoc, List.length_append]; simp
  let e := (Fin.castOrderIso hlen.symm).toEquiv
  rw [← e.prod_comp, Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hget : word[(e j.castSucc).val] = initWord[j.val] := by
      change word[j.val] = initWord[j.val]; simp [hsnoc, List.getElem_append_left j.isLt]
    rw [hget]; rfl
  · have hlast : word[(e (Fin.last initWord.length)).val] = (0, 1) := by
      change word[initWord.length] = (0, 1); simp [hsnoc]
    rw [hlast]; rfl

private lemma exists_mono_rat_pow_and_poly_sum_of_one_le {κ : Type*} [Finite κ] {n : ℕ}
    (hn : 1 ≤ n) (F : Finset (Polynomial ℚ)) (hF : ∀ p ∈ F, p.eval 0 = 0) (c : ℚ → κ) :
    ∃ (x y : ℚ) (col : κ), 1 < y ∧ y < x ∧ c x = col ∧ c y = col ∧ c (x * y ^ n) = col ∧
      ∀ p ∈ F, c (x + p.eval y) = col ∧ c (x * y ^ n + p.eval y) = col := by
  classical
  have : Nonempty κ := ⟨c 0⟩; obtain ⟨R, B, _, _, hShift⟩ := exists_mono_finsuppShift_add (κ := κ)
  let R' : ℕ := R + 1; let D : ℕ := max 1 (F.sup Polynomial.natDegree); let E : ℕ := D * n ^ R'
  have hnR'_le_E : n ^ R' ≤ E := Nat.le_mul_of_pos_left _ (le_max_left 1 _)
  let L_max : ℕ := 2 * B * R'
  let coeffSet : Finset ℚ := F.biUnion fun p ↦ (Finset.range (D + 1)).image p.coeff
  let M : ℕ := max 1 (coeffSet.sup fun q ↦ ⌈Height.mulHeight₁ q⌉₊)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ M)
  have hcoeff_ht (p : Polynomial ℚ) (hp : p ∈ F) (m : ℕ) (hm : m ≤ D) :
      Height.mulHeight₁ (p.coeff m) ≤ (M : ℝ) := by
    have hmem : p.coeff m ∈ coeffSet := Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩⟩
    exact (Nat.le_ceil _).trans (by exact_mod_cast
      (Finset.le_sup (f := fun q ↦ ⌈Height.mulHeight₁ q⌉₊) hmem).trans (le_max_right _ _))
  obtain ⟨N, _, hRam⟩ :=
    exists_orderEmb_mono_family (τ := ExpProfile L_max E) (κ := κ) (fun p ↦ p.1.val + 1) L_max
  obtain ⟨u_big, hu_gt1, _, hu_dom, hu_lead⟩ :=
    exists_strictMono_pos_dependsOnlyOnLeading_boundedExp N E M c
  obtain ⟨emb, f_col, hf_col⟩ := hRam fun (p : ExpProfile L_max E) e ↦
    c (∏ t : Fin (p.1.val + 1), u_big (e.val.orderEmbOfFin e.property t) ^ (p.2 t : ℕ))
  let v (j : Fin L_max) : ℚ := u_big (emb j)
  have hv_gt1 (j : Fin L_max) : 1 < v j := hu_gt1 (emb j)
  have hv_dom (i : Fin L_max) : (∏ j : Fin i.val, v (j.castLT
      (j.isLt.trans i.isLt)) ^ E) < v i := by
    have hmap : (∏ j : Fin i.val, v (j.castLT (j.isLt.trans i.isLt)) ^ E) =
        ∏ k ∈ Finset.univ.map (subOrderEmb emb i), u_big (k.castLT (k.isLt.trans
            (emb i).isLt)) ^ E :=
      by rw [Finset.prod_map]; rfl
    rw [hmap]; exact hu_dom (emb i) _
  let GoodBox (w : ℕ →₀ ℕ) : Prop := 1 ≤ w 0 ∧ ∀ m, w m ≤ 2 * B
  have hGood_len {w : ℕ →₀ ℕ} : GoodBox w →
      1 ≤ (expList n w R').length ∧ (expList n w R').length ≤ L_max := fun ⟨hw0, hwB⟩ ↦ by
    rw [length_expList]; exact ⟨hw0.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos R))),
      (Finset.sum_le_sum fun m _ ↦ hwB m).trans_eq (by simp [L_max]; ring)⟩
  have hexp_le_E (w : ℕ →₀ ℕ) (a : ℕ) (ha : a ∈ expList n w R') : a ≤ E :=
    (le_of_mem_expList hn w ha).trans hnR'_le_E
  let g (w : ℕ →₀ ℕ) : κ := if hw : GoodBox w then f_col
    (listToProfile (expList n w R') (hGood_len hw).1 (hGood_len hw).2 (hexp_le_E w)) else c 0
  obtain ⟨u₀, v₀, col, hu₀_0, hv₀_0, huv_supp, huv_le, hgu, hgv, hguv⟩ := hShift g
  have hu_good : GoodBox u₀ := ⟨hu₀_0, fun m ↦ (huv_le m).1.trans (by omega)⟩
  have hv_good : GoodBox v₀ := ⟨hv₀_0, fun m ↦ (huv_le m).2.trans (by omega)⟩
  have huv_good : GoodBox (finsuppShift u₀ + v₀) := ⟨by simp [hv₀_0], fun m ↦ by
    cases m with
    | zero => simp; have := (huv_le 0).2; omega
    | succ m =>
      have := (huv_le m).1; have := (huv_le (m + 1)).2
      simp only [add_apply, finsuppShift_succ]; omega⟩
  let word : List (ℕ × ℕ) := buildWord n u₀ v₀ R'
  have hword_combo : word.map (fun p ↦ p.1 * n + p.2) = expList n (finsuppShift u₀ + v₀) R' :=
    map_combo_buildWord n u₀ v₀ R'
  have hword_len_le : word.length ≤ L_max := by
    simpa [← hword_combo] using (hGood_len huv_good).2
  let y : ℚ := ∏ t : Fin word.length, v (Fin.castLE hword_len_le t) ^ word[t.val].1
  let x : ℚ := ∏ t : Fin word.length, v (Fin.castLE hword_len_le t) ^ word[t.val].2
  have hflt_u : (word.map Prod.fst).filter (· ≠ 0) = expList n u₀ R' := by
    simpa [word, R', expList, (huv_supp R le_rfl).1] using filter_fst_buildWord hn u₀ v₀ R
  have hcy : c y = col := (color_prod_of_filter_eq hf_col Prod.fst hflt_u hword_len_le
    (hGood_len hu_good).1 (hGood_len hu_good).2 (hexp_le_E u₀)).trans
    (by simpa [g, hu_good] using hgu)
  have hcx : c x = col := (color_prod_of_filter_eq hf_col Prod.snd
    (filter_snd_buildWord hn u₀ v₀ R') hword_len_le (hGood_len hv_good).1 (hGood_len hv_good).2
    (hexp_le_E v₀)).trans (by simpa [g, hv_good] using hgv)
  have hcxy : c (x * y ^ n) = col := by
    have hxy_prod : x * y ^ n = ∏ t : Fin word.length,
        u_big (emb (Fin.castLE hword_len_le t)) ^ (word[t.val].1 * n + word[t.val].2) := by
      dsimp only [x, y, v]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [pow_add, pow_mul, mul_comm]
    have hflt_uv : (word.map (fun p ↦ p.1 * n + p.2)).filter (· ≠ 0) =
        expList n (finsuppShift u₀ + v₀) R' := by rw [hword_combo, filter_expList hn]
    rw [hxy_prod]; exact (color_prod_of_filter_eq hf_col (fun p ↦ p.1 * n + p.2) hflt_uv
      hword_len_le (hGood_len huv_good).1 (hGood_len huv_good).2 (hexp_le_E _)).trans
      (by simpa [g, huv_good] using hguv)
  obtain ⟨initWord, hword_snoc₀⟩ := exists_snoc_buildWord n u₀ v₀ hv₀_0 R
  have hword_snoc : word = initWord ++ [(0, 1)] := hword_snoc₀; let L₀ : ℕ := initWord.length
  have hL₀_lt : L₀ < L_max := by
    have := congrArg List.length hword_snoc; simp at this; omega
  let i_max : Fin L_max := ⟨L₀, hL₀_lt⟩
  have hinit_bds (j : Fin L₀) : initWord[j.val].1 ≤ n ^ R' ∧ initWord[j.val].2 ≤ n ^ R' ∧
      initWord[j.val].1 * n + initWord[j.val].2 ≤ n ^ R' := mem_buildWord_bounds hn u₀ v₀ (by
    rw [show R' = R + 1 from rfl, hword_snoc₀]; exact List.mem_append_left _ (List.getElem_mem _))
  have hy_init : y = ∏ j : Fin L₀, v (j.castLT (j.isLt.trans i_max.isLt)) ^ initWord[j.val].1 := by
    simpa [y, i_max, L₀] using prod_word_snoc v hword_snoc hword_len_le hL₀_lt Prod.fst
  have hx_init : x =
      v i_max * ∏ j : Fin L₀, v (j.castLT (j.isLt.trans i_max.isLt)) ^ initWord[j.val].2 :=
    by simpa [x, i_max, L₀, mul_comm] using
      prod_word_snoc v hword_snoc hword_len_le hL₀_lt Prod.snd
  obtain ⟨j₀, hj₀_pos⟩ : ∃ j₀ : Fin L₀, 1 ≤ initWord[j₀.val].1 := by
    have hne : ((initWord.map Prod.fst).filter (· ≠ 0)) ≠ [] := fun hemp ↦ by
      have h1 := hflt_u; rw [hword_snoc, List.map_append, List.filter_append] at h1
      simp only [List.map_cons, List.map_nil, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, List.filter_nil,
        List.append_nil, hemp] at h1
      have hlen0 := congrArg List.length h1.symm; rw [length_expList, List.length_nil] at hlen0
      have hpos : 1 ≤ ∑ m ∈ Finset.range R', u₀ m := hu₀_0.trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos R)))
      omega
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne; rw [List.mem_filter] at ha
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp ha.1
    obtain ⟨idx, hidx_lt, hp_eq⟩ := List.getElem_of_mem hp_mem
    exact ⟨⟨idx, hidx_lt⟩, by have := of_decide_eq_true ha.2; rw [hp_eq]; omega⟩
  have hy_gt1 : 1 < y := by
    rw [hy_init]; exact ((hv_gt1 _).trans_le (le_self_pow₀ (hv_gt1 _).le (by omega))).trans_le
      (rat_single_le_prod (fun j ↦ one_le_pow₀ (hv_gt1 _).le) j₀)
  have hy_lt_vmax : y < v i_max := by
    rw [hy_init]; exact (rat_prod_le_prod Finset.univ
      (fun j _ ↦ pow_nonneg (zero_lt_one.trans (hv_gt1 _)).le _)
      (fun j _ ↦ pow_le_pow_right₀ (hv_gt1 _).le ((hinit_bds j).1.trans hnR'_le_E))).trans_lt
      (hv_dom i_max)
  have hvmax_le_x : v i_max ≤ x := by
    have h1 : (1 : ℚ) ≤ ∏ j : Fin L₀, v (j.castLT (j.isLt.trans i_max.isLt)) ^ initWord[j.val].2 :=
      rat_one_le_prod Finset.univ fun j _ ↦ one_le_pow₀ (hv_gt1 _).le
    have h2 : (0 : ℚ) < v i_max := zero_lt_one.trans (hv_gt1 i_max); rw [hx_init]; nlinarith
  let degToExp (d : Fin D) : {f : Fin i_max.val → Fin (E + 1) // f ≠ 0} :=
    ⟨fun j ↦ ⟨(d.val + 1) * initWord[j.val].1,
        Nat.lt_succ_of_le (Nat.mul_le_mul d.isLt (hinit_bds j).1)⟩, fun h0 ↦ by
      have hval : (d.val + 1) * initWord[j₀.val].1 = 0 := congrArg Fin.val (congrFun h0 j₀)
      have : 1 ≤ (d.val + 1) * initWord[j₀.val].1 := Nat.mul_pos (Nat.succ_pos _) hj₀_pos; omega⟩
  have hdeg_inj : Function.Injective degToExp := fun d₁ d₂ h ↦ by
    have hval := congrArg Fin.val (congrFun (congrArg Subtype.val h) j₀)
    dsimp only [degToExp] at hval
    have := Nat.eq_of_mul_eq_mul_right hj₀_pos hval; exact Fin.ext (by omega)
  have hdeg_mon (d : Fin D) : y ^ (d.val + 1) =
      ∏ j : Fin i_max.val, u_big (emb (j.castLT (j.isLt.trans i_max.isLt))) ^
          ((degToExp d).val j : ℕ) := by
    rw [hy_init, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [v, degToExp]; rw [mul_comm, pow_mul]
  let e_x (j : Fin i_max.val) : Fin (E + 1) :=
    ⟨initWord[j.val].2, Nat.lt_succ_of_le ((hinit_bds j).2.1.trans hnR'_le_E)⟩
  let e_xy (j : Fin i_max.val) : Fin (E + 1) :=
    ⟨initWord[j.val].1 * n +
        initWord[j.val].2, Nat.lt_succ_of_le ((hinit_bds j).2.2.trans hnR'_le_E)⟩
  have hlead_x : DependsOnlyOnLeading c (M : ℝ) x (fun d : Fin D ↦ y ^ (d.val + 1)) := by
    have h0 := (pull_dependsOnlyOnLeading_along_orderEmb emb hu_lead i_max e_x).comp_injective
      degToExp hdeg_inj hdeg_mon
    rwa [show u_big (emb i_max) * (∏ j : Fin i_max.val,
      u_big (emb (j.castLT (j.isLt.trans i_max.isLt))) ^ (e_x j : ℕ)) = x from hx_init.symm] at h0
  have hlead_xy : DependsOnlyOnLeading c (M : ℝ) (x * y ^ n) (fun d : Fin D ↦ y ^ (d.val + 1)) := by
    have h0 := (pull_dependsOnlyOnLeading_along_orderEmb emb hu_lead i_max e_xy).comp_injective
      degToExp hdeg_inj hdeg_mon
    have hxy_eq : u_big (emb i_max) * (∏ j : Fin i_max.val,
        u_big (emb (j.castLT (j.isLt.trans i_max.isLt))) ^ (e_xy j : ℕ)) = x * y ^ n := by
      rw [hx_init, hy_init, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine congrArg (v i_max * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      dsimp only [v, e_xy]; rw [pow_add, pow_mul, mul_comm]
    rwa [hxy_eq] at h0
  refine ⟨x, y, col, hy_gt1, hy_lt_vmax.trans_le hvmax_le_x, hcx, hcy, hcxy, fun p hp ↦ ?_⟩
  have hp_deg : p.natDegree ≤ D :=
    (Finset.le_sup (f := Polynomial.natDegree) hp).trans (le_max_right _ _)
  have hp0 : p.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hF p hp]
  have hp_eval : p.eval y = ∑ d : Fin D, p.coeff (d.val + 1) * y ^ (d.val + 1) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg), Finset.sum_range_succ', hp0,
      zero_mul, add_zero, ← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff (k + 1) * y ^ (k + 1))]
  have ha_ht (d : Fin D) : Height.mulHeight₁ (p.coeff (d.val + 1)) ≤ (M : ℝ) :=
    hcoeff_ht p hp (d.val + 1) d.isLt
  rw [hp_eval]
  exact ⟨(hlead_x.eval_one_add hM1 ha_ht).trans hcx, (hlead_xy.eval_one_add hM1 ha_ht).trans hcxy⟩

/-- **Monochromatic rational powers and zero-constant polynomial sums**: for finite `κ`, `n : ℕ`,
`F : Finset (Polynomial ℚ)` with `p.eval 0 = 0`, and `c : ℚ → κ`, there exist `1 < y < x` and
`col : κ` with `c x = c y = c (x * y ^ n) = c (x + p.eval y) = c (x * y ^ n + p.eval y) = col`. -/
theorem exists_mono_rat_pow_and_poly_sum {κ : Type*} [Finite κ] (n : ℕ)
    (F : Finset (Polynomial ℚ)) (hF : ∀ p ∈ F, p.eval 0 = 0) (c : ℚ → κ) :
    ∃ (x y : ℚ) (col : κ), 1 < y ∧ y < x ∧ c x = col ∧ c y = col ∧ c (x * y ^ n) = col ∧
      ∀ p ∈ F, c (x + p.eval y) = col ∧ c (x * y ^ n + p.eval y) = col := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x, y, col, hy, hyx, hcx, hcy, _, hpoly⟩ :=
      exists_mono_rat_pow_and_poly_sum_of_one_le (n := 1) le_rfl F hF c
    exact ⟨x, y, col, hy, hyx, hcx, hcy, by simpa using hcx,
      fun p hp ↦ ⟨(hpoly p hp).1, by simpa using (hpoly p hp).1⟩⟩
  · exact exists_mono_rat_pow_and_poly_sum_of_one_le hn F hF c

/-- **Monochromatic rational quotients and zero-constant polynomial sums**: for finite `κ`,
`n : ℕ`, `F : Finset (Polynomial ℚ)` with `p.eval 0 = 0`, and `c : ℚ → κ`, there exist `1 < y < x`
and `col : κ` with `c x = c y = c (x * (y ^ n)⁻¹) = c (x + p.eval y) = col` for all `p ∈ F`. -/
theorem exists_mono_rat_inv_pow_and_poly_sum {κ : Type*} [Finite κ] (n : ℕ)
    (F : Finset (Polynomial ℚ)) (hF : ∀ p ∈ F, p.eval 0 = 0) (c : ℚ → κ) :
    ∃ (x y : ℚ) (col : κ), 1 < y ∧ y < x ∧ c x = col ∧ c y = col ∧ c (x * (y ^ n)⁻¹) = col ∧
      ∀ p ∈ F, c (x + p.eval y) = col := by
  obtain ⟨x₀, y, col, hy, hyx₀, hcx₀, hcy, hcxy, hpoly⟩ :=
    exists_mono_rat_pow_and_poly_sum n F hF c
  have hx₀_pos : 0 < x₀ := (zero_lt_one.trans hy).trans hyx₀
  have hyn_ge1 : 1 ≤ y ^ n := one_le_pow₀ hy.le
  refine ⟨x₀ * y ^ n, y, col, hy, hyx₀.trans_le (by nlinarith), hcxy, hcy, ?_,
    fun p hp ↦ (hpoly p hp).2⟩
  rwa [mul_inv_cancel_right₀ (pow_ne_zero n (zero_lt_one.trans hy).ne')]

private noncomputable def linPolySet (k : ℕ) : Finset (Polynomial ℚ) :=
  (Finset.Icc 1 k).image fun j : ℕ ↦ Polynomial.C (j : ℚ) * Polynomial.X

private lemma eval_zero_of_mem_linPolySet {k : ℕ} {p : Polynomial ℚ} (hp : p ∈ linPolySet k) :
    p.eval 0 = 0 := by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; simp

/-- **Monochromatic rational power and arithmetic progression**: for finite `κ`, `k n : ℕ`, and
`c : ℚ → κ`, there exist `1 < y < x` and `col : κ` such that `x`, `y`, `x * y ^ n`, and
`x + j * y` (`1 ≤ j ≤ k`) all have color `col`. -/
theorem exists_mono_rat_pow_and_arithProg {κ : Type*} [Finite κ] (k n : ℕ) (c : ℚ → κ) :
    ∃ (x y : ℚ) (col : κ), 1 < y ∧ y < x ∧ c x = col ∧ c y = col ∧ c (x * y ^ n) = col ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → c (x + (j : ℚ) * y) = col := by
  obtain ⟨x, y, col, hy, hyx, hcx, hcy, hcxy, hpoly⟩ :=
    exists_mono_rat_pow_and_poly_sum n (linPolySet k) (fun _ ↦ eval_zero_of_mem_linPolySet) c
  refine ⟨x, y, col, hy, hyx, hcx, hcy, hcxy, fun j hj1 hjk ↦ ?_⟩
  simpa using (hpoly _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj1, hjk⟩))).1

/-- **Monochromatic rational quotient and arithmetic progression**: for finite `κ`, `k n : ℕ`, and
`c : ℚ → κ`, there exist `1 < y < x` and `col : κ` such that `x`, `y`, `x * (y ^ n)⁻¹`, and
`x + j * y` (`1 ≤ j ≤ k`) all have color `col`. -/
theorem exists_mono_rat_inv_pow_and_arithProg {κ : Type*} [Finite κ] (k n : ℕ) (c : ℚ → κ) :
    ∃ (x y : ℚ) (col : κ), 1 < y ∧ y < x ∧ c x = col ∧ c y = col ∧ c (x * (y ^ n)⁻¹) = col ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → c (x + (j : ℚ) * y) = col := by
  obtain ⟨x, y, col, hy, hyx, hcx, hcy, hcxy, hpoly⟩ :=
    exists_mono_rat_inv_pow_and_poly_sum n (linPolySet k) (fun _ ↦ eval_zero_of_mem_linPolySet) c
  refine ⟨x, y, col, hy, hyx, hcx, hcy, hcxy, fun j hj1 hjk ↦ ?_⟩
  simpa using hpoly _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj1, hjk⟩))

/-! ### 3. Concrete positive and hypothesis-sharpness witnesses on `ℚ` -/

/-- Positive concrete witness on the surjective two-coloring `floorParityColoring : ℚ → Fin 2`:
for every `n : ℕ`, there exist `1 < y < x` in `ℚ` such that `x`, `y`, `x * y ^ n`, and `x + y`
share the same floor parity. -/
theorem exists_mono_rat_pow_add_floorParityColoring (n : ℕ) :
    Function.Surjective floorParityColoring ∧ ∃ (x y : ℚ) (col : Fin 2), 1 < y ∧ y < x ∧
      floorParityColoring x = col ∧ floorParityColoring y = col ∧
      floorParityColoring (x * y ^ n) = col ∧ floorParityColoring (x + y) = col := by
  refine ⟨surjective_floorParityColoring, ?_⟩
  obtain ⟨x, y, col, hy, hyx, hcx, hcy, hcxy, hap⟩ :=
    exists_mono_rat_pow_and_arithProg 1 n floorParityColoring
  exact ⟨x, y, col, hy, hyx, hcx, hcy, hcxy, by simpa using hap 1 le_rfl le_rfl⟩

/-- **Sharpness of `p.eval 0 = 0`**: for `p = 1 : Polynomial ℚ` (`p.eval 0 = 1 ≠ 0`),
`floorParityColoring (x + p.eval y) ≠ floorParityColoring x` for all `x, y : ℚ`. -/
theorem floorParityColoring_add_eval_one_ne (x y : ℚ) :
    (1 : Polynomial ℚ).eval 0 ≠ 0 ∧
      floorParityColoring (x + (1 : Polynomial ℚ).eval y) ≠ floorParityColoring x := by
  refine ⟨by simp, fun heq ↦ ?_⟩; have hval := congrArg Fin.val heq
  simp only [Polynomial.eval_one, floorParityColoring_apply, Int.floor_add_one] at hval
  rcases Int.emod_two_eq_zero_or_one ⌊x⌋ with h0 | h1 <;> omega

/-- **Sharpness of `[Finite κ]`**: under `id : ℚ → ℚ`, no `1 < y < x` satisfy `id x = id y`. -/
theorem not_exists_mono_rat_id : ¬ ∃ x y : ℚ, 1 < y ∧ y < x ∧ (id : ℚ → ℚ) x = id y := by
  rintro ⟨x, y, _, hyx, hxy⟩; exact hyx.ne hxy.symm

end Combinatorics
end
