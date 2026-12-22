module

public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import PaperLib.RingTheory.NonUnitalSubring.Idealizer

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Nth
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Infinite Ramsey Extraction and Zero-Product Sequences in Non-Unital Rings

Infinite Ramsey extraction for monotone tuples and Laffey's zero-product / finite-value product
lemmas for injective sequences in associative non-unital rings, proved under standard Lean
axioms.

## Main declarations

- `NonUnitalRing.exists_infinite_isMulCommutative_of_injective_pair_mul_finite`: if pairwise
  products $w_i w_j$ ($i \ne j$) of an injective sequence lie in a finite set, then $R$ contains
  an infinite multiplicatively commutative non-unital subring.
- `NonUnitalRing.exists_infinite_isMulCommutative_of_injective_tuple_mul_zero`: if all ordered
  $(m+2)$-fold products of distinct terms of an injective sequence vanish, then $R$ contains an
  infinite multiplicatively commutative non-unital subring.
- `NonUnitalRing.exists_infinite_isMulCommutative_of_injective_tuple_mul_finite`: if all ordered
  $(m+2)$-fold products of distinct terms of an injective sequence lie in a finite set, then $R$
  contains an infinite multiplicatively commutative non-unital subring.

## References

* Ivan-Vanja Boroja, Damjana Kokol Bukovšek, Nik Stopar, *When does an infinite ring have a
  finite compressed commuting graph?*, arXiv:2411.07358 (2024) (source licensed under CC BY
  4.0).
-/

public section

section ZeroProductSequence

universe u

private theorem exists_infinite_fiber {α β : Type*} [Infinite α] [Finite β] (f : α → β) :
    ∃ y : β, Infinite {x : α // f x = y} := by
  classical
  by_contra hnot; push Not at hnot
  have huniv : (Set.univ : Set α) = ⋃ y : β, {x : α | f x = y} := by ext x; simp
  exact Set.infinite_univ (huniv ▸ Set.finite_iUnion hnot)

private theorem exists_gt_of_inj_nat {f : ℕ → ℕ} (hf : Function.Injective f) (b : ℕ) :
    ∃ n : ℕ, b < f n := by
  classical
  by_contra hnot; push Not at hnot
  have hsub : Set.range f ⊆ (Finset.range (b + 1) : Set ℕ) := by
    rintro _ ⟨n, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hnot n)))
  exact not_injective_infinite_finite _
    (Set.inclusion_injective hsub |>.comp (Set.rangeFactorization_injective.mpr hf))

private theorem injective_of_notMem_image_range {α : Type*} [DecidableEq α] {z : ℕ → α}
    (hz : ∀ n : ℕ, z (n + 1) ∉ Finset.image z (Finset.range (n + 1))) :
    Function.Injective z := by
  intro n₁ n₂ hzeq
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ : ∃ k, n₂ = k + 1 := ⟨n₂ - 1, by omega⟩
    exact absurd (hzeq ▸ Finset.mem_image.mpr ⟨n₁, Finset.mem_range.mpr hlt, rfl⟩) (hz k)
  · rfl
  · obtain ⟨k, rfl⟩ : ∃ k, n₁ = k + 1 := ⟨n₁ - 1, by omega⟩
    exact absurd (hzeq.symm ▸ Finset.mem_image.mpr ⟨n₂, Finset.mem_range.mpr hgt, rfl⟩) (hz k)

private theorem exists_monochromatic_tuple_subseq {α : Type*} [Finite α] (m : ℕ) :
    ∀ (c : (Fin (m + 1) → ℕ) → α),
      ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ f : Fin (m + 1) → ℕ, StrictMono f → c (φ ∘ f) = a := by
  induction m with
  | zero =>
    intro c
    obtain ⟨a, haInf⟩ := exists_infinite_fiber (fun n : ℕ ↦ c (fun _ ↦ n))
    let emb := Infinite.natEmbedding {n : ℕ // c (fun _ ↦ n) = a}
    have hex := exists_gt_of_inj_nat fun _ _ h ↦ emb.injective (Subtype.ext h)
    let pick : ℕ → ℕ :=
      Nat.rec (emb 0).val (fun _ prev ↦ (emb (Classical.choose (hex prev))).val)
    refine ⟨a, pick, strictMono_nat_of_lt_succ fun n ↦ Classical.choose_spec (hex (pick n)),
      fun f _ ↦ ?_⟩
    have hf_eq : pick ∘ f = fun _ ↦ pick (f 0) := by ext i; rw [Fin.eq_zero i]; rfl
    rw [hf_eq]
    cases h0 : f 0 with
    | zero => exact (emb 0).property
    | succ k => exact (emb (Classical.choose (hex (pick k)))).property
  | succ m ih_rec =>
    classical
    intro c
    let step : ℕ → Σ' (I : Set ℕ), I.Infinite :=
      Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun _ st ↦
        let n₀ := sInf st.1
        have hdiff_inf : (st.1 \ {n₀} : Set ℕ).Infinite := st.2.sdiff (Set.finite_singleton n₀)
        let e' : ℕ → ℕ := Nat.nth (· ∈ st.1 \ {n₀})
        let ih := ih_rec (fun f ↦ c (Fin.cons n₀ (fun i ↦ e' (f i))))
        let φ' := Classical.choose (Classical.choose_spec ih)
        ⟨Set.range (fun k ↦ e' (φ' k)), Set.infinite_range_of_injective fun _ _ h ↦
          (Classical.choose_spec (Classical.choose_spec ih)).1.injective
            ((Nat.nth_strictMono hdiff_inf).injective h)⟩
    let I_seq : ℕ → Set ℕ := fun k ↦ (step k).1
    have hI_inf : ∀ k : ℕ, (I_seq k).Infinite := fun k ↦ (step k).2
    let n_seq : ℕ → ℕ := fun k ↦ sInf (I_seq k)
    have hn_mem : ∀ k : ℕ, n_seq k ∈ I_seq k := fun k ↦ Nat.sInf_mem (hI_inf k).nonempty
    let col_seq : ℕ → α := fun k ↦
      let n₀ := sInf (I_seq k)
      let e' : ℕ → ℕ := Nat.nth (· ∈ I_seq k \ {n₀})
      Classical.choose (ih_rec (fun f ↦ c (Fin.cons n₀ (fun i ↦ e' (f i)))))
    have hsub_step : ∀ k : ℕ, I_seq (k + 1) ⊆ I_seq k \ {n_seq k} := by
      intro k x ⟨r, hr⟩; let n₀ := sInf (I_seq k)
      have hdiff_inf : (I_seq k \ {n₀} : Set ℕ).Infinite :=
        (hI_inf k).sdiff (Set.finite_singleton n₀)
      rw [← hr]; exact Nat.nth_mem_of_infinite hdiff_inf _
    have hsub_le : ∀ k r : ℕ, k ≤ r → I_seq r ⊆ I_seq k := by
      intro k r hkr; obtain ⟨d, rfl⟩ : ∃ d, r = k + d := ⟨r - k, by omega⟩; clear hkr
      induction d with
      | zero => exact Set.Subset.rfl
      | succ d ihd => exact fun x hx ↦ ihd (hsub_step (k + d) hx).1
    have hn_mono : StrictMono n_seq := strictMono_nat_of_lt_succ fun k ↦
      lt_of_le_of_ne (Nat.sInf_le (hsub_step k (hn_mem (k + 1))).1)
        (Ne.symm (hsub_step k (hn_mem (k + 1))).2)
    obtain ⟨a, haInf⟩ := exists_infinite_fiber col_seq
    let g_emb := Infinite.natEmbedding {k : ℕ // col_seq k = a}
    have hex_g := exists_gt_of_inj_nat fun _ _ h ↦ g_emb.injective (Subtype.ext h)
    let idx_g : ℕ → ℕ :=
      Nat.rec (g_emb 0).val (fun _ prev ↦ (g_emb (Classical.choose (hex_g prev))).val)
    have hidx_mono : StrictMono idx_g :=
      strictMono_nat_of_lt_succ fun k ↦ Classical.choose_spec (hex_g (idx_g k))
    have hidx_col : ∀ k : ℕ, col_seq (idx_g k) = a := fun k ↦ by
      cases k with
      | zero => exact (g_emb 0).property
      | succ k => exact (g_emb (Classical.choose (hex_g (idx_g k)))).property
    refine ⟨a, fun k ↦ n_seq (idx_g k), hn_mono.comp hidx_mono, fun f hf ↦ ?_⟩
    let k₀ := idx_g (f 0); let n₀ := sInf (I_seq k₀)
    have hdiff_inf : (I_seq k₀ \ {n₀} : Set ℕ).Infinite :=
      (hI_inf k₀).sdiff (Set.finite_singleton n₀)
    let e' : ℕ → ℕ := Nat.nth (· ∈ I_seq k₀ \ {n₀})
    let ih := ih_rec (fun g ↦ c (Fin.cons n₀ (fun i ↦ e' (g i))))
    let φ' := Classical.choose (Classical.choose_spec ih)
    have hφ'_mono : StrictMono φ' := (Classical.choose_spec (Classical.choose_spec ih)).1
    have hmem_tail :
        ∀ i : Fin (m + 1), ∃ r : ℕ, n_seq (idx_g (f i.succ)) = e' (φ' r) :=
      fun i ↦ by
        obtain ⟨r, hr⟩ := hsub_le (k₀ + 1) (idx_g (f i.succ))
          (Nat.succ_le_of_lt (hidx_mono (hf (Nat.zero_lt_succ i.val)))) (hn_mem _)
        exact ⟨r, hr.symm⟩
    let g : Fin (m + 1) → ℕ := fun i ↦ Classical.choose (hmem_tail i)
    have hg_spec : ∀ i : Fin (m + 1), e' (φ' (g i)) = n_seq (idx_g (f i.succ)) :=
      fun i ↦ (Classical.choose_spec (hmem_tail i)).symm
    have hg_mono : StrictMono g := fun i j hij ↦ by
      have hlt_val : e' (φ' (g i)) < e' (φ' (g j)) := by
        rw [hg_spec i, hg_spec j]; exact hn_mono (hidx_mono (hf (Nat.succ_lt_succ hij)))
      by_contra hle
      exact not_lt_of_ge
        ((Nat.nth_strictMono hdiff_inf).monotone (hφ'_mono.monotone (not_lt.mp hle))) hlt_val
    have hcons_eq :
        (fun k ↦ n_seq (idx_g k)) ∘ f = Fin.cons n₀ (fun i ↦ e' (φ' (g i))) := by
      ext j; refine Fin.cases rfl (fun i ↦ (hg_spec i).symm) j
    rw [hcons_eq]
    exact ((Classical.choose_spec (Classical.choose_spec ih)).2 g hg_mono).trans (hidx_col (f 0))

private theorem exists_monochromatic_subseq {α : Type*} [Finite α] (c : ℕ → ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i j : ℕ, i < j → c (φ i) (φ j) = a := by
  obtain ⟨a, φ, hφ, hmono⟩ := exists_monochromatic_tuple_subseq 1 (fun f ↦ c (f 0) (f 1))
  refine ⟨a, φ, hφ, fun i j hij ↦ hmono ![i, j] fun r s hrs ↦ ?_⟩
  fin_cases r <;> fin_cases s <;>
    simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrs ⊢ <;>
    first | exact hij | omega

private theorem exists_inj_diff_subseq {R : Type u} [AddGroup R]
    {v : ℕ → R} (hv_inj : Function.Injective v) :
    ∃ (pairRec : ℕ → ℕ × ℕ),
      (∀ n : ℕ, (pairRec n).1 < (pairRec n).2) ∧
      (∀ n₁ n₂ : ℕ, n₁ < n₂ → (pairRec n₁).2 < (pairRec n₂).1) ∧
      Function.Injective (fun n : ℕ ↦ v (pairRec n).1 - v (pairRec n).2) := by
  classical
  have hex : ∀ (k : ℕ) (S : Finset R), ∃ j : ℕ, k < j ∧ v k - v j ∉ S := fun k S ↦ by
    have hfinj : Function.Injective (fun n : ℕ ↦ v k - v (k + 1 + n)) :=
      fun _ _ hn ↦ by have hidx := hv_inj (sub_right_inj.mp hn); omega
    obtain ⟨_, ⟨n, rfl⟩, hyS⟩ :=
      ((Set.infinite_range_of_injective hfinj).sdiff S.finite_toSet).nonempty
    exact ⟨k + 1 + n, by omega, hyS⟩
  let stepPair : ℕ → (ℕ × ℕ) × Finset R → (ℕ × ℕ) × Finset R := fun _ st ↦
    let k := st.1.2 + 1; let j := Classical.choose (hex k st.2)
    ((k, j), insert (v k - v j) st.2)
  let state : ℕ → (ℕ × ℕ) × Finset R :=
    Nat.rec ((0, Classical.choose (hex 0 ∅)), {v 0 - v (Classical.choose (hex 0 ∅))}) stepPair
  let pairRec : ℕ → ℕ × ℕ := fun n ↦ (state n).1
  let z : ℕ → R := fun n ↦ v (pairRec n).1 - v (pairRec n).2
  have hstate_set : ∀ n : ℕ, (state n).2 = Finset.image z (Finset.range (n + 1)) := fun n ↦ by
    induction n with
    | zero => simp [state, pairRec, z]
    | succ n ihn =>
      change insert (z (n + 1)) (state n).2 = _
      simp only [ihn, Finset.range_add_one, Finset.image_insert]
  have hpair_lt : ∀ n : ℕ, (pairRec n).1 < (pairRec n).2 := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex 0 ∅)).1
    | succ n => exact (Classical.choose_spec (hex ((state n).1.2 + 1) (state n).2)).1
  have hpair_chain : ∀ n₁ n₂ : ℕ, n₁ < n₂ → (pairRec n₁).2 < (pairRec n₂).1 := by
    intro n₁ n₂ hn
    obtain ⟨d, rfl⟩ : ∃ d, n₂ = n₁ + 1 + d := ⟨n₂ - (n₁ + 1), by omega⟩; clear hn
    induction d with
    | zero => change (state n₁).1.2 < (state n₁).1.2 + 1; omega
    | succ d ihd =>
      refine lt_trans ihd (lt_trans (hpair_lt _) ?_)
      change (state (n₁ + 1 + d)).1.2 < (state (n₁ + 1 + d)).1.2 + 1; omega
  refine ⟨pairRec, hpair_lt, hpair_chain, injective_of_notMem_image_range fun n ↦ ?_⟩
  rw [← hstate_set n]; exact (Classical.choose_spec (hex ((state n).1.2 + 1) (state n).2)).2

private def leftTupleProd {R : Type u} [Mul R] : ∀ {n : ℕ}, (Fin (n + 1) → R) → R
  | 0, f => f 0
  | _ + 1, f => leftTupleProd (fun i ↦ f i.castSucc) * f (Fin.last _)

private theorem leftTupleProd_eq_tupleProd {R : Type u} [Semigroup R] :
    ∀ {n : ℕ} (f : Fin (n + 1) → R), leftTupleProd f = NonUnitalSubring.tupleProd f
  | 0, _ => rfl
  | n + 1, f => by
    change leftTupleProd (fun i : Fin (n + 1) ↦ f i.castSucc) * f (Fin.last (n + 1)) = _
    rw [leftTupleProd_eq_tupleProd (fun i : Fin (n + 1) ↦ f i.castSucc),
      NonUnitalSubring.tupleProd_succ]
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [NonUnitalSubring.tupleProd_succ (fun i : Fin (m + 2) ↦ f i.castSucc),
        NonUnitalSubring.tupleProd_succ (fun i : Fin (m + 2) ↦ f i.succ), mul_assoc]
      exact congrArg (f 0 * ·) (ih (fun i : Fin (m + 2) ↦ f i.succ))

private theorem leftTupleProd_update_sub {R : Type u} [NonUnitalRing R] :
    ∀ {n : ℕ} (f : Fin (n + 1) → R) (k : Fin (n + 1)) (a b : R),
      leftTupleProd (Function.update f k (a - b)) =
        leftTupleProd (Function.update f k a) - leftTupleProd (Function.update f k b)
  | 0, f, k, a, b => by rw [Fin.eq_zero k]; simp [leftTupleProd]
  | n + 1, f, k, a, b => by
    refine Fin.lastCases ?_ ?_ k
    · simp only [leftTupleProd, Function.update_self]
      have hcast : ∀ x : R,
          (fun i : Fin (n + 1) ↦ Function.update f (Fin.last (n + 1)) x i.castSucc) =
          fun i : Fin (n + 1) ↦ f i.castSucc :=
        fun x ↦ funext fun i ↦ Function.update_of_ne (Fin.castSucc_ne_last i) x f
      rw [hcast (a - b), hcast a, hcast b, mul_sub]
    · intro j; simp only [leftTupleProd]
      have hlast : ∀ x : R,
          Function.update f j.castSucc x (Fin.last (n + 1)) = f (Fin.last (n + 1)) :=
        fun x ↦ Function.update_of_ne (Fin.castSucc_ne_last j).symm x f
      have hcast : ∀ x : R,
          (fun i : Fin (n + 1) ↦ Function.update f j.castSucc x i.castSucc) =
          Function.update (fun i : Fin (n + 1) ↦ f i.castSucc) j x := by
        intro x; ext i; by_cases hij : i = j
        · subst hij; simp
        · have hij' : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective _ h)
          simp [hij, hij']
      rw [hlast (a - b), hlast a, hlast b, hcast (a - b), hcast a, hcast b,
        leftTupleProd_update_sub (fun i ↦ f i.castSucc) j a b, sub_mul]

private theorem false_of_injective_pair_mul_finite {R : Type u} [NonUnitalRing R]
    (hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S)
    {w : ℕ → R} (hw_inj : Function.Injective w)
    {T : Finset R} (hT : ∀ i j : ℕ, i ≠ j → w i * w j ∈ T) : False := by
  classical
  let col : ℕ → ℕ → T × T := fun i j ↦
    if hne : i ≠ j then (⟨w i * w j, hT i j hne⟩, ⟨w j * w i, hT j i hne.symm⟩)
    else (⟨w 0 * w 1, hT 0 1 Nat.zero_ne_one⟩, ⟨w 1 * w 0, hT 1 0 Nat.one_ne_zero⟩)
  obtain ⟨⟨⟨a₁, _⟩, ⟨a₂, _⟩⟩, φ, hφ, hmono⟩ := exists_monochromatic_subseq col
  let v : ℕ → R := fun n ↦ w (φ n)
  obtain ⟨pairRec, hpair_lt, hpair_chain, hz_inj⟩ :=
    exists_inj_diff_subseq (hw_inj.comp hφ.injective)
  let z : ℕ → R := fun n ↦ v (pairRec n).1 - v (pairRec n).2
  have hv_mul : ∀ i j : ℕ, i < j → v i * v j = a₁ ∧ v j * v i = a₂ := fun i j hij ↦ by
    have h := hmono i j hij; dsimp only [col] at h
    rw [dite_eq_left_of_eq_true (eq_true (hφ hij).ne)] at h
    exact ⟨congrArg Subtype.val (congrArg Prod.fst h), congrArg Subtype.val (congrArg Prod.snd h)⟩
  have hzero_pair : ∀ p q r s : ℕ, p < q → r < s → q < r →
      (v p - v q) * (v r - v s) = 0 ∧ (v r - v s) * (v p - v q) = 0 := fun p q r s hpq hrs hqr ↦ by
    have hpr := lt_trans hpq hqr; have hps := lt_trans hpr hrs; have hqs := lt_trans hqr hrs
    refine ⟨?_, ?_⟩
    · rw [sub_mul, mul_sub, mul_sub, (hv_mul _ _ hpr).1, (hv_mul _ _ hps).1,
        (hv_mul _ _ hqr).1, (hv_mul _ _ hqs).1]; simp
    · rw [sub_mul, mul_sub, mul_sub, (hv_mul _ _ hpr).2, (hv_mul _ _ hqr).2,
        (hv_mul _ _ hps).2, (hv_mul _ _ hqs).2]; simp
  let Z : NonUnitalSubring R := NonUnitalSubring.closure (Set.range z)
  have hZcomm : IsMulCommutative Z := by
    refine NonUnitalSubring.isMulCommutative_closure ?_
    rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ _
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · obtain ⟨h1, h2⟩ := hzero_pair _ _ _ _ (hpair_lt m₁) (hpair_lt m₂) (hpair_chain m₁ m₂ hlt)
      dsimp only [z]; rw [Commute, SemiconjBy, h1, h2]
    · exact Commute.refl _
    · obtain ⟨h1, h2⟩ := hzero_pair _ _ _ _ (hpair_lt m₂) (hpair_lt m₁) (hpair_chain m₂ m₁ hgt)
      dsimp only [z]; rw [Commute, SemiconjBy, h1, h2]
  have : Finite Z := hNoInf Z hZcomm
  exact not_injective_infinite_finite
    (fun n : ℕ ↦ (⟨z n, NonUnitalSubring.subset_closure ⟨n, rfl⟩⟩ : Z))
    fun _ _ h ↦ hz_inj (congrArg Subtype.val h)

private theorem false_of_injective_tuple_mul_zero {R : Type u} [NonUnitalRing R]
    (hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S) :
    ∀ (m : ℕ) (w : ℕ → R), Function.Injective w →
      (∀ f : Fin (m + 2) → R, (∀ i, f i ∈ Set.range w) →
        Function.Injective f → leftTupleProd f = 0) → False
  | 0, w, hw_inj, hprod =>
    false_of_injective_pair_mul_finite hNoInf hw_inj (T := {0}) fun a b hab ↦ by
      rw [Finset.mem_singleton]
      simpa [leftTupleProd] using hprod ![w a, w b] (fun i ↦ by fin_cases i <;> exact ⟨_, rfl⟩)
        (fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;>
            simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
              Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hij ⊢
          · exact absurd (hw_inj hij) hab
          · exact absurd (hw_inj hij) hab.symm)
  | m + 1, w, hw_inj, hprod => by
    classical
    by_cases hbound : ∃ (B : Finset ℕ) (T : Finset R), ∀ i ∉ B, ∀ j ∉ B, i ≠ j → w i * w j ∈ T
    · obtain ⟨B, T, hBT⟩ := hbound
      have : Infinite (Set.univ \ (B : Set ℕ) : Set ℕ) :=
        (Set.infinite_univ.sdiff B.finite_toSet).to_subtype
      let enum := Infinite.natEmbedding (Set.univ \ (B : Set ℕ) : Set ℕ)
      exact false_of_injective_pair_mul_finite hNoInf
        (fun _ _ h ↦ enum.injective (Subtype.ext (hw_inj h))) (T := T) fun i j hij ↦
        hBT _ (enum i).property.2 _ (enum j).property.2 fun h ↦ hij (enum.injective (Subtype.ext h))
    · push Not at hbound
      let step : ℕ → (ℕ × ℕ) × (Finset ℕ × Finset R) → (ℕ × ℕ) × (Finset ℕ × Finset R) :=
        fun _ st ↦
          let ex := hbound st.2.1 st.2.2
          let i := Classical.choose ex; let j := Classical.choose (Classical.choose_spec ex).2
          ((i, j), ({i, j} ∪ st.2.1, insert (w i * w j) st.2.2))
      let ex0 := hbound ∅ ∅
      let i0 := Classical.choose ex0; let j0 := Classical.choose (Classical.choose_spec ex0).2
      let state : ℕ → (ℕ × ℕ) × (Finset ℕ × Finset R) :=
        Nat.rec ((i0, j0), ({i0, j0}, {w i0 * w j0})) step
      let p : ℕ → ℕ × ℕ := fun n ↦ (state n).1
      let z : ℕ → R := fun n ↦ w (p n).1 * w (p n).2
      have hstate_acc : ∀ n : ℕ,
          (state n).2.1 = (Finset.range (n + 1)).biUnion (fun r ↦ {(p r).1, (p r).2}) ∧
          (state n).2.2 = Finset.image z (Finset.range (n + 1)) := fun n ↦ by
        induction n with
        | zero => simp [state, p, z]
        | succ n ihn =>
          refine ⟨?_, ?_⟩
          · change {(p (n + 1)).1, (p (n + 1)).2} ∪ (state n).2.1 = _
            rw [ihn.1]; conv_rhs => rw [Finset.range_add_one, Finset.biUnion_insert]
          · change insert (z (n + 1)) (state n).2.2 = _
            rw [ihn.2]; conv_rhs => rw [Finset.range_add_one, Finset.image_insert]
      have hp_ne : ∀ n : ℕ, (p n).1 ≠ (p n).2 := fun n ↦ by
        cases n with
        | zero => exact (Classical.choose_spec (Classical.choose_spec ex0).2).2.1
        | succ n => exact (Classical.choose_spec (Classical.choose_spec
            (hbound (state n).2.1 (state n).2.2)).2).2.1
      have hp_disj : ∀ r n : ℕ, r < n →
          (p n).1 ≠ (p r).1 ∧ (p n).1 ≠ (p r).2 ∧ (p n).2 ≠ (p r).1 ∧ (p n).2 ≠ (p r).2 := by
        intro r n hrn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hi_not : (p (k + 1)).1 ∉ (state k).2.1 :=
          (Classical.choose_spec (hbound (state k).2.1 (state k).2.2)).1
        have hj_not : (p (k + 1)).2 ∉ (state k).2.1 :=
          (Classical.choose_spec (Classical.choose_spec
            (hbound (state k).2.1 (state k).2.2)).2).1
        rw [(hstate_acc k).1] at hi_not hj_not
        have hr_mem : r ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
        have h1_mem : (p r).1 ∈ (Finset.range (k + 1)).biUnion (fun s ↦ {(p s).1, (p s).2}) :=
          Finset.mem_biUnion.mpr ⟨r, hr_mem, by simp⟩
        have h2_mem : (p r).2 ∈ (Finset.range (k + 1)).biUnion (fun s ↦ {(p s).1, (p s).2}) :=
          Finset.mem_biUnion.mpr ⟨r, hr_mem, by simp⟩
        exact ⟨fun h ↦ hi_not (h ▸ h1_mem), fun h ↦ hi_not (h ▸ h2_mem),
          fun h ↦ hj_not (h ▸ h1_mem), fun h ↦ hj_not (h ▸ h2_mem)⟩
      have hz_inj : Function.Injective z := injective_of_notMem_image_range fun n ↦ by
        rw [← (hstate_acc n).2]; exact (Classical.choose_spec (Classical.choose_spec
          (hbound (state n).2.1 (state n).2.2)).2).2.2
      refine false_of_injective_tuple_mul_zero hNoInf m z hz_inj fun g hg_mem hg_inj ↦ ?_
      let idx : Fin (m + 2) → ℕ := fun i ↦ Classical.choose (hg_mem i)
      have hidx_spec : ∀ i : Fin (m + 2), z (idx i) = g i :=
        fun i ↦ Classical.choose_spec (hg_mem i)
      have hidx_inj : Function.Injective idx := fun i j hij ↦
        hg_inj (by rw [← hidx_spec i, ← hidx_spec j, hij])
      let flatIdx : Fin (2 * (m + 2)) → ℕ := fun k ↦
        if k.val % 2 =
            0 then (p (idx ⟨k.val / 2, by omega⟩)).1 else (p (idx ⟨k.val / 2, by omega⟩)).2
      have hflat_inj : Function.Injective flatIdx := by
        intro k₁ k₂ hfeq; dsimp only [flatIdx] at hfeq
        let q₁ : Fin (m + 2) := ⟨k₁.val / 2, by omega⟩; let q₂ : Fin (m + 2) :=
            ⟨k₂.val / 2, by omega⟩
        by_cases hq : q₁ = q₂
        · have hdiv : k₁.val / 2 = k₂.val / 2 := congrArg Fin.val hq
          have hqfin : (⟨k₁.val / 2, by omega⟩ : Fin (m + 2)) = ⟨k₂.val / 2, by omega⟩ :=
            Fin.ext hdiv
          by_cases hm1 : k₁.val % 2 = 0 <;> by_cases hm2 : k₂.val % 2 = 0
          · exact Fin.ext (by omega)
          · simp only [hm1, hm2, ↓reduceIte, hqfin] at hfeq; exact absurd hfeq (hp_ne _)
          · simp only [hm1, hm2, ↓reduceIte, hqfin] at hfeq; exact absurd hfeq.symm (hp_ne _)
          · exact Fin.ext (by omega)
        · obtain ⟨h11, h12, h21, h22⟩ :
              (p (idx q₁)).1 ≠ (p (idx q₂)).1 ∧ (p (idx q₁)).1 ≠ (p (idx q₂)).2 ∧
              (p (idx q₁)).2 ≠ (p (idx q₂)).1 ∧ (p (idx q₁)).2 ≠ (p (idx q₂)).2 :=
            (lt_or_gt_of_ne (fun h ↦ hq (hidx_inj h))).elim
              (fun h ↦ let d := hp_disj _ _ h; ⟨d.1.symm, d.2.2.1.symm, d.2.1.symm, d.2.2.2.symm⟩)
              (fun h ↦ hp_disj _ _ h)
          by_cases hm1 : k₁.val % 2 = 0 <;> by_cases hm2 : k₂.val % 2 = 0 <;>
            simp only [hm1, hm2, ↓reduceIte] at hfeq
          · exact absurd hfeq h11
          · exact absurd hfeq h12
          · exact absurd hfeq h21
          · exact absurd hfeq h22
      have hprefix_zero : leftTupleProd (fun i : Fin (m + 3) ↦
          w (flatIdx ⟨i.val, lt_of_lt_of_le i.isLt (by omega : m + 3 ≤ 2 * (m + 2))⟩)) = 0 :=
        hprod _ (fun _ ↦ ⟨_, rfl⟩) fun _ _ hij ↦ Fin.ext (Fin.mk.inj (hflat_inj (hw_inj hij)))
      have hpair_prod : ∀ n : ℕ, (hn : n ≤ m + 1) →
          leftTupleProd (fun k : Fin (2 * n + 2) ↦ w (flatIdx ⟨k.val, by omega⟩)) =
          leftTupleProd (fun i : Fin (n + 1) ↦ g ⟨i.val, by omega⟩) := by
        intro n; induction n with
        | zero =>
          intro _
          have he0 : (0 : ℕ) % 2 = 0 := rfl; have ho1 : ¬ ((1 : ℕ) % 2 = 0) := by omega
          have hm1 : 1 % (2 * (m + 2)) = 1 := Nat.mod_eq_of_lt (by omega)
          have hd1 : (1 : ℕ) / 2 = 0 := rfl
          simp [leftTupleProd, flatIdx, he0, ho1, hm1, hd1, z, hidx_spec]
        | succ n ihn =>
          intro hn
          have he : (2 * n + 2) % 2 = 0 := by omega
          have ho : ¬ ((2 * n + 3) % 2 = 0) := by omega
          have hd1 : (2 * n + 2) / 2 = n + 1 := by omega
          have hd2 : (2 * n + 3) / 2 = n + 1 := by omega
          have hpair_last : w (flatIdx ⟨2 * n + 2, by omega⟩) *
              w (flatIdx ⟨2 * n + 3, by omega⟩) = g ⟨n + 1, by omega⟩ := by
            simp only [flatIdx, he, ho, ↓reduceIte, hd1, hd2]
            exact hidx_spec ⟨n + 1, by omega⟩
          have hstep1 :
              leftTupleProd (fun k : Fin (2 * (n + 1) + 2) ↦ w (flatIdx ⟨k.val, by omega⟩)) =
              leftTupleProd (fun k : Fin (2 * n + 2) ↦ w (flatIdx ⟨k.val, by omega⟩)) *
              (w (flatIdx ⟨2 * n + 2, by omega⟩) * w (flatIdx ⟨2 * n + 3, by omega⟩)) := by
            simp only [leftTupleProd, mul_assoc]; rfl
          rw [hstep1, ihn (by omega), hpair_last]; rfl
      have htake_prod : ∀ r : ℕ, (hr1 : m + 2 ≤ r) → (hr2 : r ≤ 2 * (m + 1) + 1) →
          leftTupleProd (fun k : Fin (r + 1) ↦ w (flatIdx ⟨k.val, by omega⟩)) = 0 := by
        intro r hr1 hr2; obtain ⟨d, rfl⟩ : ∃ d, r = (m + 2) + d := ⟨r - (m + 2), by omega⟩
        induction d with
        | zero => exact hprefix_zero
        | succ d ihd =>
          change leftTupleProd
            (fun k : Fin (m + 2 + d + 1) ↦ w (flatIdx ⟨k.val, by omega⟩)) * _ = 0
          rw [ihd (by omega) (by omega), zero_mul]
      have hg_eq : g = fun i : Fin (m + 2) ↦ g ⟨i.val, by omega⟩ := rfl
      rw [hg_eq, ← hpair_prod (m + 1) le_rfl, htake_prod (2 * (m + 1) + 1) (by omega) le_rfl]

private theorem false_of_injective_tuple_mul_finite {R : Type u} [NonUnitalRing R]
    (hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S)
    {m : ℕ} {w : ℕ → R} (hw_inj : Function.Injective w)
    {T : Finset R}
    (hprod : ∀ f : Fin (m + 2) → R, (∀ i, f i ∈ Set.range w) →
      Function.Injective f → leftTupleProd f ∈ T) : False := by
  classical
  let col : (Fin (m + 2) → ℕ) → (Equiv.Perm (Fin (m + 2)) → T) := fun f σ ↦
    if hmono : StrictMono f then
      ⟨leftTupleProd (fun i : Fin (m + 2) ↦ w (f (σ i))),
        hprod _ (fun _ ↦ ⟨_, rfl⟩) fun _ _ hij ↦ σ.injective (hmono.injective (hw_inj hij))⟩
    else
      ⟨leftTupleProd (fun i : Fin (m + 2) ↦ w i.val),
        hprod _ (fun _ ↦ ⟨_, rfl⟩) fun _ _ hij ↦ Fin.ext (hw_inj hij)⟩
  obtain ⟨c₀, φ, hφ, hmono⟩ := exists_monochromatic_tuple_subseq (m + 1) col
  let v : ℕ → R := fun k ↦ w (φ k)
  have hv_const : ∀ (g : Fin (m + 2) → ℕ) (σ : Equiv.Perm (Fin (m + 2))),
      StrictMono g → leftTupleProd (fun i : Fin (m + 2) ↦ v (g (σ i))) = (c₀ σ).val :=
    fun g σ hg ↦ by
      have h := congrFun (hmono g hg) σ; dsimp only [col] at h
      rw [dite_eq_left_of_eq_true (eq_true (hφ.comp hg))] at h; exact congrArg Subtype.val h
  obtain ⟨pairRec, hpair_lt, hpair_chain, hz_inj⟩ :=
    exists_inj_diff_subseq (hw_inj.comp hφ.injective)
  let z : ℕ → R := fun n ↦ v (pairRec n).1 - v (pairRec n).2
  refine false_of_injective_tuple_mul_zero hNoInf m z hz_inj fun f hf_mem hf_inj ↦ ?_
  let idx : Fin (m + 2) → ℕ := fun i ↦ Classical.choose (hf_mem i)
  have hidx_spec : ∀ i : Fin (m + 2), z (idx i) = f i := fun i ↦ Classical.choose_spec (hf_mem i)
  have hidx_inj : Function.Injective idx := fun i j hij ↦
    hf_inj (by rw [← hidx_spec i, ← hidx_spec j, hij])
  let sortEquiv : Fin (m + 2) ≃o Finset.univ.image idx :=
    Finset.orderIsoOfFin (Finset.univ.image idx)
      (by rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin])
  let g : Fin (m + 2) → ℕ := fun i ↦ (sortEquiv i).val
  have hg_mono : StrictMono g := fun _ _ hij ↦ sortEquiv.strictMono hij
  have hg_mem : ∀ i : Fin (m + 2), ∃ j : Fin (m + 2), g j = idx i := fun i ↦
    ⟨sortEquiv.symm ⟨idx i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
      congrArg Subtype.val (sortEquiv.apply_symm_apply _)⟩
  let σFun : Fin (m + 2) → Fin (m + 2) := fun i ↦ Classical.choose (hg_mem i)
  have hσ_spec : ∀ i : Fin (m + 2), g (σFun i) = idx i := fun i ↦ Classical.choose_spec (hg_mem i)
  let σ : Equiv.Perm (Fin (m + 2)) :=
    Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card σFun).mpr
      ⟨fun i j hij ↦ hidx_inj (by rw [← hσ_spec i, ← hσ_spec j, hij]), rfl⟩)
  have hsplit : ∀ (b : Fin (m + 2) → ℕ),
      (∀ i : Fin (m + 2), (pairRec (g (σ i))).1 ≤ b i ∧ b i ≤ (pairRec (g (σ i))).2) →
      leftTupleProd (fun i : Fin (m + 2) ↦ v (b i)) = (c₀ σ).val := fun b hb ↦ by
    let b' : Fin (m + 2) → ℕ := fun j ↦ b (σ⁻¹ j)
    have hb'_mono : StrictMono b' := fun j₁ j₂ hj ↦ by
      have h1 := (hb (σ.symm j₁)).2; have h3 := (hb (σ.symm j₂)).1
      rw [Equiv.apply_symm_apply] at h1 h3
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hpair_chain (g j₁) (g j₂) (hg_mono hj)) h3)
    have hcongr :
        (fun i : Fin (m + 2) ↦ v (b i)) = (fun i : Fin (m + 2) ↦ v (b' (σ i))) :=
      funext fun i ↦ congrArg v (congrArg b (σ.symm_apply_apply i).symm)
    rw [hcongr]; exact hv_const b' σ hb'_mono
  have hdiff_eq :
      f = fun i : Fin (m + 2) ↦ v (pairRec (g (σ i))).1 - v (pairRec (g (σ i))).2 := by
    ext i; rw [← hidx_spec i, ← hσ_spec i]; rfl
  rw [hdiff_eq]
  have hind : ∀ (d : ℕ) (hd : d ≤ m + 1) (h : Fin (m + 2) → R),
      (∀ i : Fin (m + 2), m + 1 - d ≤ i.val →
        h i = v (pairRec (g (σ i))).1 - v (pairRec (g (σ i))).2) →
      (∀ i : Fin (m + 2), i.val < m + 1 - d →
        ∃ bi : ℕ, (pairRec (g (σ i))).1 ≤ bi ∧ bi ≤ (pairRec (g (σ i))).2 ∧ h i = v bi) →
      leftTupleProd h = 0 := by
    intro d; induction d with
    | zero =>
      intro _ h hlast hprev; let kLast : Fin (m + 2) := Fin.last (m + 1)
      let b : Fin (m + 2) → ℕ := fun i ↦
        if hi : i.val < m + 1 then Classical.choose (hprev i hi) else (pairRec (g (σ i))).1
      have hb_bounds : ∀ i : Fin (m + 2),
          (pairRec (g (σ i))).1 ≤ b i ∧ b i ≤ (pairRec (g (σ i))).2 := fun i ↦ by
        dsimp only [b]; split_ifs with hi
        · exact ⟨(Classical.choose_spec (hprev i hi)).1, (Classical.choose_spec (hprev i hi)).2.1⟩
        · exact ⟨le_rfl, le_of_lt (hpair_lt _)⟩
      have hh_upd : h = Function.update (fun i ↦ v (b i)) kLast
          (v (pairRec (g (σ kLast))).1 - v (pairRec (g (σ kLast))).2) := by
        ext i; by_cases hik : i = kLast
        · subst hik; simp [hlast kLast (by simp [kLast])]
        · have hi_lt : i.val < m + 1 := by
            have hne : i.val ≠ m + 1 := fun heq ↦ hik (Fin.ext heq); omega
          rw [Function.update_of_ne hik]; dsimp only [b]
          rw [dite_eq_left_of_eq_true (eq_true hi_lt)]
          exact (Classical.choose_spec (hprev i hi_lt)).2.2
      rw [hh_upd, leftTupleProd_update_sub]
      have hterm : ∀ r : ℕ, (pairRec (g (σ kLast))).1 ≤ r → r ≤ (pairRec (g (σ kLast))).2 →
          leftTupleProd (Function.update (fun i ↦ v (b i)) kLast (v r)) = (c₀ σ).val :=
        fun r hr1 hr2 ↦ by
          have heq : Function.update (fun i ↦ v (b i)) kLast (v r) =
              fun i ↦ v (Function.update b kLast r i) := by
            ext i; by_cases hik : i = kLast <;> simp [hik]
          rw [heq]; refine hsplit _ fun i ↦ ?_
          by_cases hik : i = kLast
          · subst hik; simp [hr1, hr2]
          · simpa [hik] using hb_bounds i
      rw [hterm _ le_rfl (le_of_lt (hpair_lt _)),
        hterm _ (le_of_lt (hpair_lt _)) le_rfl, sub_self]
    | succ d ihd =>
      intro hd h hge hlt; let k : Fin (m + 2) := ⟨m + 1 - (d + 1), by omega⟩
      have hk_val : k.val = m + 1 - (d + 1) := rfl
      have hk_eq : h k = v (pairRec (g (σ k))).1 - v (pairRec (g (σ k))).2 := hge k (by omega)
      have hh_upd : h = Function.update h k
          (v (pairRec (g (σ k))).1 - v (pairRec (g (σ k))).2) := by
        ext i; by_cases hik : i = k <;> simp [hik, hk_eq]
      rw [hh_upd, leftTupleProd_update_sub]
      have hstep_ih : ∀ x : ℕ, (pairRec (g (σ k))).1 ≤ x → x ≤ (pairRec (g (σ k))).2 →
          leftTupleProd (Function.update h k (v x)) = 0 := fun x hx1 hx2 ↦ by
        refine ihd (by omega) (Function.update h k (v x)) ?_ ?_
        · intro i hi; have hik : i ≠ k := fun heq ↦ by have := congrArg Fin.val heq; omega
          rw [Function.update_of_ne hik]; exact hge i (by omega)
        · intro i hi; by_cases hik : i = k
          · subst hik; exact ⟨x, hx1, hx2, Function.update_self _ _ _⟩
          · rw [Function.update_of_ne hik]; exact hlt i (by omega)
      rw [hstep_ih _ le_rfl (le_of_lt (hpair_lt _)),
        hstep_ih _ (le_of_lt (hpair_lt _)) le_rfl, sub_self]
  exact hind (m + 1) le_rfl _ (fun _ _ ↦ rfl) (fun i hi ↦ by omega)

/-- **Pairwise Finite-Product Extraction**: If an injective sequence $(w_n)_{n \ge 0}$ in an
associative non-unital ring $R$ has all off-diagonal products $w_i w_j$ ($i \ne j$) inside a
finite set $T$, then $R$ contains an infinite multiplicatively commutative non-unital subring. -/
theorem NonUnitalRing.exists_infinite_isMulCommutative_of_injective_pair_mul_finite
    {R : Type u} [NonUnitalRing R]
    {w : ℕ → R} (hw_inj : Function.Injective w)
    {T : Finset R} (hT : ∀ i j : ℕ, i ≠ j → w i * w j ∈ T) :
    ∃ S : NonUnitalSubring R, Infinite S ∧ IsMulCommutative S := by
  classical
  by_contra hNoInf_raw; push Not at hNoInf_raw
  have hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S :=
    fun S hcomm ↦ Set.not_infinite.mp fun hinf ↦ hNoInf_raw S hinf.to_subtype hcomm
  exact false_of_injective_pair_mul_finite hNoInf hw_inj hT

/-- **Zero-Product Sequence Extraction**: If an injective sequence $(w_n)_{n \ge 0}$ in an
associative non-unital ring $R$ satisfies $w_{i_0} w_{i_1} \cdots w_{i_{m+1}} = 0$ for every
injective $(m+2)$-tuple $(i_0, \dots, i_{m+1})$, then $R$ contains an infinite multiplicatively
commutative non-unital subring. -/
theorem NonUnitalRing.exists_infinite_isMulCommutative_of_injective_tuple_mul_zero
    {R : Type u} [NonUnitalRing R]
    (m : ℕ) {w : ℕ → R} (hw_inj : Function.Injective w)
    (hprod : ∀ f : Fin (m + 2) → R, (∀ i, f i ∈ Set.range w) →
      Function.Injective f → NonUnitalSubring.tupleProd f = 0) :
    ∃ S : NonUnitalSubring R, Infinite S ∧ IsMulCommutative S := by
  classical
  by_contra hNoInf_raw; push Not at hNoInf_raw
  have hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S :=
    fun S hcomm ↦ Set.not_infinite.mp fun hinf ↦ hNoInf_raw S hinf.to_subtype hcomm
  exact false_of_injective_tuple_mul_zero hNoInf m w hw_inj fun f hf_mem hf_inj ↦
    (leftTupleProd_eq_tupleProd f).trans (hprod f hf_mem hf_inj)

/-- **Finite-Value Tuple-Product Extraction**: If an injective sequence $(w_n)_{n \ge 0}$ in an
associative non-unital ring $R$ has all ordered $(m+2)$-fold products of distinct terms inside a
finite set $T$, then $R$ contains an infinite multiplicatively commutative non-unital subring. -/
theorem NonUnitalRing.exists_infinite_isMulCommutative_of_injective_tuple_mul_finite
    {R : Type u} [NonUnitalRing R]
    {m : ℕ} {w : ℕ → R} (hw_inj : Function.Injective w)
    {T : Finset R}
    (hprod : ∀ f : Fin (m + 2) → R, (∀ i, f i ∈ Set.range w) →
      Function.Injective f → NonUnitalSubring.tupleProd f ∈ T) :
    ∃ S : NonUnitalSubring R, Infinite S ∧ IsMulCommutative S := by
  classical
  by_contra hNoInf_raw; push Not at hNoInf_raw
  have hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S :=
    fun S hcomm ↦ Set.not_infinite.mp fun hinf ↦ hNoInf_raw S hinf.to_subtype hcomm
  exact false_of_injective_tuple_mul_finite hNoInf hw_inj fun f hf_mem hf_inj ↦
    leftTupleProd_eq_tupleProd f ▸ hprod f hf_mem hf_inj

end ZeroProductSequence

end
