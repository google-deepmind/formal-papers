module

public import PaperLib.Logic.Temporal.Operations
import PaperLib.Logic.Temporal.NormalForms
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Symmetric-Group Closure for Temporal Structures Violating Cyclic Separation

This module proves the combinatorial permutation-generation core of Cameron's classification of
first-order reducts of $(\mathbb{Q}; <)$: whenever a temporal structure $(L, \mathbb{Q})$ has
only injective endomorphisms and admits an endomorphism violating the 4-ary cyclic separation
relation `relSep`, its relations are preserved by all permutations of $\mathbb{Q}$.

1. **Erdős–Szekeres and gap extraction** (`erdos_szekeres`, `exists_monotone_in_gap`): every
   injective sequence of length $m^2 + 1$ in $\mathbb{Q}$ has a strictly monotone or anti-monotone
   subsequence of length $m + 1$, yielding arbitrarily large monotone blocks lying inside single
   gaps of any 4-point configuration.
2. **Finite symmetric-group generation** (`perm_generated_by_adj_swaps`,
   `perm_generated_by_cyc_and_one_swap`): any submonoid of $\mathrm{Sym}(\mathrm{Fin}\,n)$
   containing all adjacent transpositions, or containing a full $n$-cycle together with one
   adjacent transposition, equals the entire symmetric group.
3. **Full permutation invariance** (`isPreservedByAllPermutations_of_not_relSep`): every
   endomorphism violating `relSep` realizes all permutations of `Fin n` for every $n$, and hence
   every bijection of $\mathbb{Q}$ is an $L$-automorphism.

## Main results

* `PaperLib.Temporal.isPreservedByAllPermutations_of_not_relSep`: any temporal structure with only
  injective endomorphisms and an endomorphism violating `relSep` is preserved by all permutations
  of $\mathbb{Q}$.

## References

* P. J. Cameron, "Transitivity of permutation groups on unordered sets", *Mathematische
  Zeitschrift* 148:127–139, 1976, doi:10.1007/BF01214702.
* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010, Theorem 20, doi:10.1145/1667053.1667058.
-/

public section

namespace PaperLib.Temporal

open FirstOrder FirstOrder.Language PaperLib.ModelTheory PaperLib.UniversalAlgebra

universe u v

private abbrev IsEndP (L : Language.{u, v}) [L.Structure ℚ] (e : ℚ → ℚ) : Prop :=
  IsStructurePolymorphism L (fun a : Fin 1 → ℚ => e (a 0))

private theorem isEndP_iff (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ] (e : ℚ → ℚ) :
    IsEndP L e ↔ ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → ℚ),
      Structure.RelMap r x → Structure.RelMap r (e ∘ x) := by
  rw [IsEndP, isStructurePolymorphism_iff_forall_rel]
  exact ⟨fun h _ r x hx => h r (fun _ => x) (fun _ => hx),
    fun h _ r rows hrows => h r (rows 0) (hrows 0)⟩

private theorem isEndP_id (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ] :
    IsEndP L id := (isEndP_iff L id).mpr fun _ _ hx => hx

private theorem isEndP_comp {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    {e₁ e₂ : ℚ → ℚ} (h₁ : IsEndP L e₁) (h₂ : IsEndP L e₂) : IsEndP L (e₁ ∘ e₂) :=
  (isEndP_iff L _).mpr fun r x hx =>
    (isEndP_iff L e₁).mp h₁ r (e₂ ∘ x) ((isEndP_iff L e₂).mp h₂ r x hx)

private theorem isEndP_orderIso (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ]
    [htemp : IsTemporalStructure L] (α : ℚ ≃o ℚ) : IsEndP L α :=
  (isEndP_iff L α).mpr fun r _ hx => (htemp.definable_rel r).map_orderIso α hx

/-- Erdős–Szekeres monotone subsequence theorem: any injective sequence `f : Fin (m * m + 1) → ℚ`
contains a strictly monotone or strictly anti-monotone subsequence of length `m + 1`. -/
private theorem erdos_szekeres (m : ℕ) (f : Fin (m * m + 1) → ℚ) (hinj : Function.Injective f) :
    ∃ (sub : Fin (m + 1) → Fin (m * m + 1)), StrictMono sub ∧
      (StrictMono (f ∘ sub) ∨ StrictAnti (f ∘ sub)) := by
  classical
  let incChains (i : Fin (m * m + 1)) : Finset (Finset (Fin (m * m + 1))) :=
    Finset.univ.filter fun S =>
      i ∈ S ∧ (∀ x ∈ S, x ≤ i) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y
  let decChains (i : Fin (m * m + 1)) : Finset (Finset (Fin (m * m + 1))) :=
    Finset.univ.filter fun S =>
      i ∈ S ∧ (∀ x ∈ S, x ≤ i) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → f y < f x
  have hsing : ∀ (i : Fin (m * m + 1)), ({i} : Finset _) ∈ incChains i ∧
      ({i} : Finset _) ∈ decChains i := fun i =>
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i,
      fun x hx => (Finset.mem_singleton.mp hx).le,
      fun x hx y hy hxy => absurd ((Finset.mem_singleton.mp hx).trans
        (Finset.mem_singleton.mp hy).symm) hxy.ne⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i,
      fun x hx => (Finset.mem_singleton.mp hx).le,
      fun x hx y hy hxy => absurd ((Finset.mem_singleton.mp hx).trans
        (Finset.mem_singleton.mp hy).symm) hxy.ne⟩⟩
  have hinc_ne : ∀ i, (incChains i).Nonempty := fun i => ⟨{i}, (hsing i).1⟩
  have hdec_ne : ∀ i, (decChains i).Nonempty := fun i => ⟨{i}, (hsing i).2⟩
  let incLen (i : Fin (m * m + 1)) : ℕ := (incChains i).sup' (hinc_ne i) Finset.card
  let decLen (i : Fin (m * m + 1)) : ℕ := (decChains i).sup' (hdec_ne i) Finset.card
  have hinc_pos : ∀ i, 1 ≤ incLen i := fun i => Finset.le_sup' Finset.card (hsing i).1
  have hdec_pos : ∀ i, 1 ≤ decLen i := fun i => Finset.le_sup' Finset.card (hsing i).2
  have hpair_inj : Function.Injective (fun i => (incLen i, decLen i)) := by
    have hlt_ne : ∀ i j : Fin (m * m + 1), i < j → (incLen i, decLen i) ≠ (incLen j, decLen j) := by
      intro i j hlt hij
      rcases lt_or_gt_of_ne (hinj.ne hlt.ne) with hfl | hfg
      · obtain ⟨S, hS_mem, hS_card⟩ := Finset.exists_mem_eq_sup' (hinc_ne i) Finset.card
        obtain ⟨_, hiS, hleS, hmonoS⟩ := Finset.mem_filter.mp hS_mem
        have hj_not : j ∉ S := fun hj => not_lt_of_ge (hleS j hj) hlt
        have hSj : insert j S ∈ incChains j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j S, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · exact le_rfl
            · exact (hleS x hxS).trans hlt.le
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxS <;>
              rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact absurd hxy (lt_irrefl _)
            · exact absurd (lt_trans hlt (lt_of_lt_of_le hxy (hleS y hyS))) (lt_irrefl _)
            · rcases eq_or_lt_of_le (hleS x hxS) with rfl | hxi
              · exact hfl
              · exact (hmonoS x hxS i hiS hxi).trans hfl
            · exact hmonoS x hxS y hyS hxy
        have hle_j : (insert j S).card ≤ incLen j := Finset.le_sup' Finset.card hSj
        rw [Finset.card_insert_of_notMem hj_not] at hle_j
        have h1 : incLen i = incLen j := congrArg Prod.fst hij
        have hSc : S.card = incLen i := hS_card.symm
        omega
      · obtain ⟨S, hS_mem, hS_card⟩ := Finset.exists_mem_eq_sup' (hdec_ne i) Finset.card
        obtain ⟨_, hiS, hleS, hantiS⟩ := Finset.mem_filter.mp hS_mem
        have hj_not : j ∉ S := fun hj => not_lt_of_ge (hleS j hj) hlt
        have hSj : insert j S ∈ decChains j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j S, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · exact le_rfl
            · exact (hleS x hxS).trans hlt.le
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxS <;>
              rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact absurd hxy (lt_irrefl _)
            · exact absurd (lt_trans hlt (lt_of_lt_of_le hxy (hleS y hyS))) (lt_irrefl _)
            · rcases eq_or_lt_of_le (hleS x hxS) with rfl | hxi
              · exact hfg
              · exact hfg.trans (hantiS x hxS i hiS hxi)
            · exact hantiS x hxS y hyS hxy
        have hle_j : (insert j S).card ≤ decLen j := Finset.le_sup' Finset.card hSj
        rw [Finset.card_insert_of_notMem hj_not] at hle_j
        have h2 : decLen i = decLen j := congrArg Prod.snd hij
        have hSc : S.card = decLen i := hS_card.symm
        omega
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_ne i j hlt hij
    · exact hlt_ne j i hgt hij.symm
  have hex_big : ∃ i, m + 1 ≤ incLen i ∨ m + 1 ≤ decLen i := by
    by_contra hall
    push Not at hall
    let g : Fin (m * m + 1) → Fin m × Fin m :=
      fun i => (⟨incLen i - 1, by have h1 := hinc_pos i; have h2 := (hall i).1; omega⟩,
        ⟨decLen i - 1, by have h1 := hdec_pos i; have h2 := (hall i).2; omega⟩)
    have hg_inj : Function.Injective g := fun i j hij => by
      apply hpair_inj
      have h1 : incLen i - 1 = incLen j - 1 := congrArg (fun p => p.1.val) hij
      have h2 : decLen i - 1 = decLen j - 1 := congrArg (fun p => p.2.val) hij
      have hi1 := hinc_pos i; have hj1 := hinc_pos j
      have hi2 := hdec_pos i; have hj2 := hdec_pos j
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin, Fintype.card_prod] at hcard
    omega
  obtain ⟨i, hinc_big | hdec_big⟩ := hex_big
  · obtain ⟨S, hS_mem, hS_card⟩ := Finset.exists_mem_eq_sup' (hinc_ne i) Finset.card
    obtain ⟨_, _, _, hmonoS⟩ := Finset.mem_filter.mp hS_mem
    let listS := S.sort (· ≤ ·)
    have hlen : m + 1 ≤ listS.length := by rw [Finset.length_sort, ← hS_card]; exact hinc_big
    let sub : Fin (m + 1) → Fin (m * m + 1) :=
      fun k => listS.get ⟨k.val, lt_of_lt_of_le k.isLt hlen⟩
    have hsub_mono : StrictMono sub := fun a b hab =>
      lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (S.pairwise_sort (· ≤ ·)) hab)
        ((List.nodup_iff_injective_get.mp (S.sort_nodup (· ≤ ·))).ne
          (fun h => hab.ne (Fin.ext (Fin.mk.inj h))))
    refine ⟨sub, hsub_mono, Or.inl fun a b hab => ?_⟩
    exact hmonoS _ ((S.mem_sort (· ≤ ·)).mp (List.get_mem listS _))
      _ ((S.mem_sort (· ≤ ·)).mp (List.get_mem listS _)) (hsub_mono hab)
  · obtain ⟨S, hS_mem, hS_card⟩ := Finset.exists_mem_eq_sup' (hdec_ne i) Finset.card
    obtain ⟨_, _, _, hantiS⟩ := Finset.mem_filter.mp hS_mem
    let listS := S.sort (· ≤ ·)
    have hlen : m + 1 ≤ listS.length := by rw [Finset.length_sort, ← hS_card]; exact hdec_big
    let sub : Fin (m + 1) → Fin (m * m + 1) :=
      fun k => listS.get ⟨k.val, lt_of_lt_of_le k.isLt hlen⟩
    have hsub_mono : StrictMono sub := fun a b hab =>
      lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (S.pairwise_sort (· ≤ ·)) hab)
        ((List.nodup_iff_injective_get.mp (S.sort_nodup (· ≤ ·))).ne
          (fun h => hab.ne (Fin.ext (Fin.mk.inj h))))
    refine ⟨sub, hsub_mono, Or.inr fun a b hab => ?_⟩
    exact hantiS _ ((S.mem_sort (· ≤ ·)).mp (List.get_mem listS _))
      _ ((S.mem_sort (· ≤ ·)).mp (List.get_mem listS _)) (hsub_mono hab)

private theorem exists_monotone_in_gap (m : ℕ) (e : ℚ → ℚ) (hinj : Function.Injective e)
    (u : Fin 4 → ℚ) (base : ℚ) (hstep : ∀ k : Fin (16 * (m * m) + 16), ∀ j : Fin 4,
      base + (k.val : ℚ) ≠ u j) :
    ∃ (sub : Fin (m + 1) → ℚ), StrictMono sub ∧
      (∀ i, base ≤ sub i ∧ sub i ≤ base + (16 * (m * m) + 16 : ℚ)) ∧
      (StrictMono (e ∘ sub) ∨ StrictAnti (e ∘ sub)) ∧
      ∀ (j : Fin 4), (∀ i, e (sub i) < e (u j)) ∨ (∀ i, e (u j) < e (sub i)) := by
  classical
  let N : ℕ := 16 * (m * m) + 16
  let col (k : Fin N) : Fin 4 → Bool := fun j => decide (e (base + (k.val : ℚ)) < e (u j))
  have hsum : (Finset.univ : Finset (Fin 4 → Bool)).sum
      (fun c => (Finset.univ.filter fun k : Fin N => col k = c).card) = N := by
    rw [← Finset.card_biUnion]
    · have hun : (Finset.univ.biUnion fun c : Fin 4 → Bool =>
          Finset.univ.filter fun k : Fin N => col k = c) = Finset.univ := by ext k; simp
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hex_c : ∃ c : Fin 4 → Bool, m * m + 1 ≤
      (Finset.univ.filter fun k : Fin N => col k = c).card := by
    by_contra hall
    push Not at hall
    have hle : (Finset.univ : Finset (Fin 4 → Bool)).sum
        (fun c => (Finset.univ.filter fun k : Fin N => col k = c).card) ≤
        (Finset.univ : Finset (Fin 4 → Bool)).sum (fun _ => m * m) :=
      Finset.sum_le_sum fun c _ => Nat.lt_succ_iff.mp (hall c)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul] at hle
    dsimp [N] at hle; omega
  obtain ⟨c, hc⟩ := hex_c
  let S := Finset.univ.filter fun k : Fin N => col k = c
  let listS := S.sort (· ≤ ·)
  have hlen : m * m + 1 ≤ listS.length := by rw [Finset.length_sort]; exact hc
  let pick : Fin (m * m + 1) → Fin N := fun k => listS.get ⟨k.val, lt_of_lt_of_le k.isLt hlen⟩
  have hpick_mono : StrictMono pick := fun a b hab =>
    lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (S.pairwise_sort (· ≤ ·)) hab)
      ((List.nodup_iff_injective_get.mp (S.sort_nodup (· ≤ ·))).ne
        (fun h => hab.ne (Fin.ext (Fin.mk.inj h))))
  let pts : Fin (m * m + 1) → ℚ := fun k => base + ((pick k).val : ℚ)
  have hpts_mono : StrictMono pts := fun a b hab => by
    dsimp [pts]; linarith [Nat.cast_lt (α := ℚ).mpr (hpick_mono hab)]
  obtain ⟨subIdx, hsubIdx, hmon⟩ := erdos_szekeres m (e ∘ pts) (hinj.comp hpts_mono.injective)
  refine ⟨pts ∘ subIdx, hpts_mono.comp hsubIdx, fun i => ?_, hmon, fun j => ?_⟩
  · dsimp [pts]
    have h1 : (0 : ℚ) ≤ ((pick (subIdx i)).val : ℚ) := Nat.cast_nonneg _
    have h2 : ((pick (subIdx i)).val : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr (pick (subIdx i)).isLt.le
    exact ⟨by linarith, by dsimp [N] at h2; push_cast at h2 ⊢; linarith⟩
  · have hcol_eq : ∀ i, col (pick (subIdx i)) j = c j := fun i => by
      have hm : pick (subIdx i) ∈ S := (S.mem_sort (· ≤ ·)).mp (List.get_mem listS _)
      exact congrFun (Finset.mem_filter.mp hm).2 j
    cases hcj : c j with
    | true =>
      left; intro i
      have h := hcol_eq i; rw [hcj] at h
      exact of_decide_eq_true h
    | false =>
      right; intro i
      have h := hcol_eq i; rw [hcj] at h
      have hnot : ¬e (pts (subIdx i)) < e (u j) := of_decide_eq_false h
      have hne : e (pts (subIdx i)) ≠ e (u j) := hinj.ne (hstep (pick (subIdx i)) j)
      exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm

private def RealizesPerm (f : ℚ → ℚ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ xs : Fin n → ℚ, StrictMono xs ∧ ∀ i j : Fin n, f (xs i) < f (xs j) ↔ π i < π j

private theorem realizesPerm_id {n : ℕ} : RealizesPerm id (1 : Equiv.Perm (Fin n)) :=
  ⟨fun i => (i.val : ℚ), fun _ _ h => Nat.cast_lt.mpr h, fun _ _ => Nat.cast_lt⟩

private theorem realizesPerm_mul {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] {n : ℕ} {f g : ℚ → ℚ} {π σ : Equiv.Perm (Fin n)}
    (hf : IsEndP L f) (hg : IsEndP L g)
    (hπ : RealizesPerm f π) (hσ : RealizesPerm g σ) :
    ∃ h : ℚ → ℚ, IsEndP L h ∧ RealizesPerm h (σ * π) := by
  obtain ⟨xs, hxs, hπ_ord⟩ := hπ
  obtain ⟨ys, hys, hσ_ord⟩ := hσ
  have hsrc : StrictMono (fun k : Fin n => f (xs (π.symm k))) := fun a b hab => by
    rw [hπ_ord]; simpa using hab
  obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating (fun k => f (xs (π.symm k))) ys hsrc hys
  refine ⟨g ∘ α ∘ f, isEndP_comp hg (isEndP_comp (isEndP_orderIso L α) hf), xs, hxs, fun i j => ?_⟩
  have hi : α (f (xs i)) = ys (π i) := by have := hα (π i); simpa using this
  have hj : α (f (xs j)) = ys (π j) := by have := hα (π j); simpa using this
  simp only [Function.comp_apply, hi, hj, hσ_ord]; rfl

private theorem realizesPerm_inv {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : ∃ f : ℚ → ℚ, IsEndP L f ∧ RealizesPerm f π) :
    ∃ g : ℚ → ℚ, IsEndP L g ∧ RealizesPerm g π⁻¹ := by
  have hpow : ∀ k : ℕ, ∃ f : ℚ → ℚ, IsEndP L f ∧ RealizesPerm f (π ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨id, isEndP_id L, realizesPerm_id⟩
    | succ k ih =>
      obtain ⟨f, hf, hfk⟩ := ih; obtain ⟨g, hg, hg1⟩ := hπ
      rw [pow_succ']; exact realizesPerm_mul hf hg hfk hg1
  have hpos : 0 < orderOf π := orderOf_pos π
  obtain ⟨f, hf, hfp⟩ := hpow (orderOf π - 1)
  have heq : π ^ (orderOf π - 1) = π⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  exact ⟨f, hf, heq ▸ hfp⟩

private def cycPerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  left_inv i := by
    ext; dsimp only; have hi := i.isLt
    by_cases h : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rw [show i.val + 1 = n by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega)]; omega
  right_inv i := by
    ext; dsimp only; have hi := i.isLt; have hn := NeZero.pos n
    by_cases h : i.val = 0
    · have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h, zero_add, h1, show n - 1 + 1 = n by omega, Nat.mod_self]
    · have h1 : (i.val - 1) % n = i.val - 1 := Nat.mod_eq_of_lt (by omega)
      rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
        h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

private theorem revPerm_mul_self (n : ℕ) : revPerm n * revPerm n = 1 := by
  ext i; simp [revPerm]; omega

private theorem cycPerm_val {n : ℕ} [NeZero n] (t : Fin n) :
    (cycPerm n t).val = if t.val + 1 < n then t.val + 1 else 0 := by
  change (t.val + 1) % n = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have ht := t.isLt; rw [show t.val + 1 = n by omega, Nat.mod_self]

private theorem cycPerm_inv_val {n : ℕ} [NeZero n] (t : Fin n) :
    ((cycPerm n)⁻¹ t).val = if t.val = 0 then n - 1 else t.val - 1 := by
  change (t.val + n - 1) % n = _
  have ht := t.isLt
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show t.val + n - 1 = (t.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private theorem revPerm_val {n : ℕ} (t : Fin n) : (revPerm n t).val = n - 1 - t.val := rfl

private theorem swap_fin_val {n : ℕ} (a b t : Fin n) :
    (Equiv.swap a b t).val = if t.val = a.val then b.val else if t.val =
      b.val then a.val else t.val := by
  by_cases h1 : t = a
  · subst h1; simp
  · by_cases h2 : t = b
    · subst h2; simp [show t.val ≠ a.val from fun h => h1 (Fin.ext h)]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h1' : t.val ≠ a.val := fun h => h1 (Fin.ext h)
      have h2' : t.val ≠ b.val := fun h => h2 (Fin.ext h)
      simp [h1', h2']

private theorem perm_generated_by_adj_swaps {n : ℕ} (H : Set (Equiv.Perm (Fin n)))
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hswaps : ∀ (i : ℕ) (hi : i + 1 < n),
      Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ ∈ H) :
    ∀ π : Equiv.Perm (Fin n), π ∈ H := by
  classical
  let invCount (π : Equiv.Perm (Fin n)) : ℕ :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ π p.2 < π p.1).card
  suffices hind : ∀ (k : ℕ) (π : Equiv.Perm (Fin n)), invCount π ≤ k → π ∈ H from
    fun π => hind (invCount π) π le_rfl
  intro k
  induction k with
  | zero =>
    intro π hk
    have h0 : invCount π = 0 := Nat.le_zero.mp hk
    have hmono : StrictMono π := fun a b hab => by
      by_contra hnot
      have hgt : π b < π a := lt_of_le_of_ne (not_lt.mp hnot) (π.injective.ne hab.ne).symm
      have hmem : (a, b) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          fun p => p.1 < p.2 ∧ π p.2 < π p.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hgt⟩
      have hpos : 0 < invCount π := Finset.card_pos.mpr ⟨(a, b), hmem⟩
      omega
    have hπ1 : π = 1 := by
      have hle : ∀ i : Fin n, i ≤ π i := by
        intro ⟨i, hi⟩
        induction i with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have h1 := ih (by omega)
          have h2 : π ⟨i, by omega⟩ < π ⟨i + 1, hi⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
      have hge : ∀ i : Fin n, π i ≤ i := fun i => by
        by_contra hgt
        have hlt : i < π i := lt_of_not_ge hgt
        have hsum1 : ∑ j : Fin n, (j : ℕ) = ∑ j : Fin n, ((π j : Fin n) : ℕ) :=
          (Equiv.sum_comp π (fun j : Fin n => (j : ℕ))).symm
        have hlt_sum : ∑ j : Fin n, (j : ℕ) < ∑ j : Fin n, ((π j : Fin n) : ℕ) :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      ext i; exact le_antisymm (hge i) (hle i)
    exact hπ1 ▸ h1
  | succ k ih =>
    intro π hk
    by_cases h0 : invCount π = 0
    · exact ih π (by omega)
    · have hex : ∃ (i : ℕ) (hi : i + 1 < n), π ⟨i + 1, hi⟩ < π ⟨i, by omega⟩ := by
        by_contra hall
        push Not at hall
        have hmono : ∀ a b : Fin n, a < b → π a < π b := by
          intro a b hab
          suffices hstep : ∀ d : ℕ, ∀ (x : ℕ) (hx : x + d < n),
              π ⟨x, by omega⟩ ≤ π ⟨x + d, hx⟩ by
            have hle := hstep (b.val - a.val) a.val (by omega)
            have hEq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b := by ext; dsimp; omega
            rw [hEq] at hle
            exact lt_of_le_of_ne hle (π.injective.ne hab.ne)
          intro d
          induction d with
          | zero => intro x hx; exact le_rfl
          | succ d ihd => intro x hx; exact (ihd x (by omega)).trans (hall (x + d) (by omega))
        obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hfilt := (Finset.mem_filter.mp hab).2
        exact (hmono a b hfilt.1).not_gt hfilt.2
      obtain ⟨i, hi, hinv⟩ := hex
      let s : Equiv.Perm (Fin n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
      let π' : Equiv.Perm (Fin n) := π * s
      have hcard_lt : invCount π' < invCount π := by
        let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ π p.2 < π p.1
        let S' := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ π' p.2 < π' p.1
        have hmap : ∀ p ∈ S', (s p.1, s p.2) ∈ S ∧
            (s p.1, s p.2) ≠ (⟨i, by omega⟩, ⟨i + 1, hi⟩) := by
          intro p hp
          obtain ⟨_, hp12, hlt'⟩ := Finset.mem_filter.mp hp
          have hπ'eq : ∀ x, π' x = π (s x) := fun _ => rfl
          rw [hπ'eq, hπ'eq] at hlt'
          have hne_pair : p ≠ (⟨i, by omega⟩, ⟨i + 1, hi⟩) := by
            intro heq; rw [heq] at hlt'
            rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt'
            exact hinv.not_gt hlt'
          have hslt : s p.1 < s p.2 := by
            by_cases h1 : p.1 = ⟨i, by omega⟩
            · have h2 : p.2 ≠ ⟨i + 1, hi⟩ := fun h2 => hne_pair (Prod.ext h1 h2)
              have h2gt : i + 1 < p.2.val := by
                have hp12' : p.1.val < p.2.val := hp12
                have hp1i : p.1.val = i := congrArg Fin.val h1
                have hp2ne : p.2.val ≠ i + 1 := fun h => h2 (Fin.ext h); omega
              have hs1 : s p.1 = ⟨i + 1, hi⟩ := by rw [h1]; exact Equiv.swap_apply_left _ _
              have hs2 : s p.2 = p.2 := Equiv.swap_apply_of_ne_of_ne
                (fun h => by have := congrArg Fin.val h; omega) h2
              rw [hs1, hs2]; exact h2gt
            · by_cases h1' : p.1 = ⟨i + 1, hi⟩
              · have h2gt : i + 1 < p.2.val := by
                  have hp12' : p.1.val < p.2.val := hp12
                  have hp1i : p.1.val = i + 1 := congrArg Fin.val h1'; omega
                have hs1 : s p.1 = ⟨i, by omega⟩ := by rw [h1']; exact Equiv.swap_apply_right _ _
                have hs2 : s p.2 = p.2 := Equiv.swap_apply_of_ne_of_ne
                  (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)
                  (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)
                rw [hs1, hs2]; change i < p.2.val; omega
              · have hs1 : s p.1 = p.1 := Equiv.swap_apply_of_ne_of_ne h1 h1'
                by_cases h2 : p.2 = ⟨i, by omega⟩
                · have h1lt : p.1.val < i := by
                    have hp12' : p.1.val < p.2.val := hp12
                    have hp2i : p.2.val = i := congrArg Fin.val h2; omega
                  have hs2 : s p.2 = ⟨i + 1, hi⟩ := by rw [h2]; exact Equiv.swap_apply_left _ _
                  rw [hs1, hs2]; change p.1.val < i + 1; omega
                · by_cases h2' : p.2 = ⟨i + 1, hi⟩
                  · have h1lt : p.1.val < i := by
                      have hp12' : p.1.val < p.2.val := hp12
                      have hp2i : p.2.val = i + 1 := congrArg Fin.val h2'
                      have hp1ne : p.1.val ≠ i := fun h => h1 (Fin.ext h); omega
                    have hs2 : s p.2 = ⟨i, by omega⟩ := by
                      rw [h2']; exact Equiv.swap_apply_right _ _
                    rw [hs1, hs2]; exact h1lt
                  · rw [hs1, Equiv.swap_apply_of_ne_of_ne h2 h2']; exact hp12
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslt, hlt'⟩, fun heq => ?_⟩
          have hp1 : p.1 = ⟨i + 1, hi⟩ := by simpa [s] using congrArg s (congrArg Prod.fst heq)
          have hp2 : p.2 = ⟨i, by omega⟩ := by simpa [s] using congrArg s (congrArg Prod.snd heq)
          have hp12' : p.1.val < p.2.val := hp12; rw [hp1, hp2] at hp12'; dsimp at hp12'; omega
        let img := S'.image (fun p => (s p.1, s p.2))
        have hinj_s : Function.Injective (fun p : Fin n × Fin n => (s p.1, s p.2)) :=
          fun p q h => Prod.ext (s.injective (congrArg Prod.fst h))
            (s.injective (congrArg Prod.snd h))
        have hsub : img ⊆ S.erase (⟨i, by omega⟩, ⟨i + 1, hi⟩) := by
          intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          exact Finset.mem_erase.mpr ⟨(hmap p hp).2, (hmap p hp).1⟩
        have hmem_ij : ((⟨i, by omega⟩ : Fin n), (⟨i + 1, hi⟩ : Fin n)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self i, hinv⟩
        calc invCount π' = S'.card := rfl
          _ = img.card := (Finset.card_image_of_injective S' hinj_s).symm
          _ ≤ (S.erase (⟨i, by omega⟩, ⟨i + 1, hi⟩)).card := Finset.card_le_card hsub
          _ < S.card := Finset.card_erase_lt_of_mem hmem_ij
      have hmul_eq : π' * s = π := by dsimp [π', s]; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      exact hmul_eq ▸ hmul π' (ih π' (by omega)) s (hswaps i hi)

private theorem perm_generated_by_cyc_and_one_swap {n : ℕ} [NeZero n]
    (H : Set (Equiv.Perm (Fin n)))
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hinv : ∀ a ∈ H, a⁻¹ ∈ H)
    (hcyc : cycPerm n ∈ H)
    {a b : Fin n} (hswap : Equiv.swap a b ∈ H) (hab : b.val = a.val + 1) :
    ∀ π : Equiv.Perm (Fin n), π ∈ H := by
  have hk : a.val + 1 < n := hab ▸ b.isLt
  have ha_eq : (⟨a.val, by omega⟩ : Fin n) = a := Fin.ext rfl
  have hb_eq : (⟨a.val + 1, hk⟩ : Fin n) = b := Fin.ext hab.symm
  have hswap' : Equiv.swap (⟨a.val, by omega⟩ : Fin n) ⟨a.val + 1, hk⟩ ∈ H := by
    rwa [ha_eq, hb_eq]
  let k : ℕ := a.val
  have hpow : ∀ m : ℕ, (cycPerm n) ^ m ∈ H := fun m => by
    induction m with
    | zero => exact h1
    | succ m ih => rw [pow_succ]; exact hmul _ ih _ hcyc
  have hpow_val : ∀ (m : ℕ) (i : Fin n), ((cycPerm n) ^ m) i =
      ⟨(i.val + m) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := fun m => by
    induction m with
    | zero => intro i; ext; simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      intro i; rw [pow_succ', Equiv.Perm.mul_apply, ih i]; ext
      change ((i.val + m) % n + 1) % n = (i.val + (m + 1)) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  apply perm_generated_by_adj_swaps H h1 hmul
  intro i hi
  let shift : ℕ := (i + n - k) % n
  have hshift_k : ((cycPerm n) ^ shift) ⟨k, by omega⟩ = ⟨i, by omega⟩ := by
    rw [hpow_val]; ext; change (k + (i + n - k) % n) % n = i
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show k + (i + n - k) = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hshift_k1 : ((cycPerm n) ^ shift) ⟨k + 1, hk⟩ = ⟨i + 1, hi⟩ := by
    rw [hpow_val]; ext; change (k + 1 + (i + n - k) % n) % n = i + 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show k + 1 + (i + n - k) = (i + 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hconj : (cycPerm n) ^ shift * Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ *
      ((cycPerm n) ^ shift)⁻¹ = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
    ext x; simp only [Equiv.Perm.mul_apply]; rw [← hshift_k, ← hshift_k1]
    by_cases hx1 : x = ((cycPerm n) ^ shift) ⟨k, by omega⟩
    · subst hx1; simp
    · by_cases hx2 : x = ((cycPerm n) ^ shift) ⟨k + 1, hk⟩
      · subst hx2; simp
      · have h1' : ((cycPerm n) ^ shift)⁻¹ x ≠ ⟨k, by omega⟩ := fun h => hx1 (by rw [← h]; simp)
        have h2' : ((cycPerm n) ^ shift)⁻¹ x ≠ ⟨k + 1, hk⟩ := fun h => hx2 (by rw [← h]; simp)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne hx1 hx2]; simp
  exact hconj ▸ hmul _ (hmul _ (hpow shift) _ hswap') _ (hinv _ (hpow shift))

private theorem sep_violation_pattern_trichotomy {v : Fin 4 → ℚ} {c : ℚ}
    (hsep : ¬(![v 0, v 2, v 1, v 3] ∈ relSep))
    (hinj : Function.Injective v) (hne : ∀ i, v i ≠ c) :
    (∃ i j : Fin 4, i < j ∧
      ((v i < c ∧ v j < c) ∨ (c < v i ∧ c < v j)) ∧ v j < v i) ∨
    (∃ i j k : Fin 4, i < j ∧ j < k ∧ v i < v k ∧ v k < c ∧ c < v j) ∨
    (∃ i j k : Fin 4, i < j ∧ j < k ∧ v j < c ∧ c < v i ∧ v i < v k) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hno1, hno2, hno3⟩ := hnot
  have hlt_or_gt : ∀ i : Fin 4, v i < c ∨ c < v i := fun i => lt_or_gt_of_ne (hne i)
  have hincA : ∀ i j : Fin 4, i < j → v i < c → v j < c → v i < v j := fun i j hij hi hj =>
    lt_of_le_of_ne (hno1 i j hij (Or.inl ⟨hi, hj⟩)) (hinj.ne hij.ne)
  have hincB : ∀ i j : Fin 4, i < j → c < v i → c < v j → v i < v j := fun i j hij hi hj =>
    lt_of_le_of_ne (hno1 i j hij (Or.inr ⟨hi, hj⟩)) (hinj.ne hij.ne)
  rcases hlt_or_gt 0 with h0 | h0 <;> rcases hlt_or_gt 1 with h1 | h1 <;>
    rcases hlt_or_gt 2 with h2 | h2 <;> rcases hlt_or_gt 3 with h3 | h3
  · exact hsep (Or.inl ⟨hincA 0 1 (by decide) h0 h1, hincA 1 2 (by decide) h1 h2,
      hincA 2 3 (by decide) h2 h3⟩)
  · exact hsep (Or.inl ⟨hincA 0 1 (by decide) h0 h1, hincA 1 2 (by decide) h1 h2, h2.trans h3⟩)
  · exact (hno2 0 2 3 (by decide) (by decide) (hincA 0 3 (by decide) h0 h3) h3).not_gt h2
  · exact hsep (Or.inl ⟨hincA 0 1 (by decide) h0 h1, h1.trans h2, hincB 2 3 (by decide) h2 h3⟩)
  · exact (hno2 0 1 2 (by decide) (by decide) (hincA 0 2 (by decide) h0 h2) h2).not_gt h1
  · exact (hno2 0 1 2 (by decide) (by decide) (hincA 0 2 (by decide) h0 h2) h2).not_gt h1
  · exact (hno2 0 1 3 (by decide) (by decide) (hincA 0 3 (by decide) h0 h3) h3).not_gt h1
  · exact hsep (Or.inl ⟨h0.trans h1, hincB 1 2 (by decide) h1 h2, hincB 2 3 (by decide) h2 h3⟩)
  · exact hsep (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hincA 1 2 (by decide) h1 h2,
      hincA 2 3 (by decide) h2 h3, h3.trans h0⟩))))))
  · exact (hno3 0 1 3 (by decide) (by decide) h1 h0).not_gt (hincB 0 3 (by decide) h0 h3)
  · exact (hno3 0 1 2 (by decide) (by decide) h1 h0).not_gt (hincB 0 2 (by decide) h0 h2)
  · exact (hno3 0 1 2 (by decide) (by decide) h1 h0).not_gt (hincB 0 2 (by decide) h0 h2)
  · exact hsep (Or.inr (Or.inr (Or.inr (Or.inl ⟨hincA 2 3 (by decide) h2 h3,
      h3.trans h0, hincB 0 1 (by decide) h0 h1⟩))))
  · exact (hno3 0 2 3 (by decide) (by decide) h2 h0).not_gt (hincB 0 3 (by decide) h0 h3)
  · exact hsep (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.trans h0,
      hincB 0 1 (by decide) h0 h1, hincB 1 2 (by decide) h1 h2⟩)))))))
  · exact hsep (Or.inl ⟨hincB 0 1 (by decide) h0 h1, hincB 1 2 (by decide) h1 h2,
      hincB 2 3 (by decide) h2 h3⟩)

private theorem perm_gen_inc_inc {n : ℕ} (hn : 4 ≤ n) (H : Set (Equiv.Perm (Fin n)))
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hinv : ∀ a ∈ H, a⁻¹ ∈ H)
    {u : Fin 4 → ℚ} (hu : StrictMono u)
    {Ls Rs : Fin n → ℚ} (hLs : StrictMono Ls) (hRs : StrictMono Rs)
    (hLu : ∀ i, Ls i < u 0) (huR : ∀ i, u 3 < Rs i)
    {e : ℚ → ℚ} (hinj : Function.Injective e)
    (hreal : ∀ (xs : Fin n → ℚ) (π : Equiv.Perm (Fin n)), StrictMono xs →
      (∀ i j, e (xs i) < e (xs j) ↔ π i < π j) → π ∈ H)
    (hns : ¬(![e (u 0), e (u 2), e (u 1), e (u 3)] ∈ relSep))
    (hLm : StrictMono (e ∘ Ls)) (hRm : StrictMono (e ∘ Rs))
    (hLg : ∀ j : Fin 4, (∀ i, e (Ls i) < e (u j)) ∨ (∀ i, e (u j) < e (Ls i)))
    (hRg : ∀ j : Fin 4, (∀ i, e (Rs i) < e (u j)) ∨ (∀ i, e (u j) < e (Rs i))) :
    ∀ π : Equiv.Perm (Fin n), π ∈ H := by
  let _ : NeZero n := ⟨by omega⟩
  by_cases hall_g0 : (∀ j : Fin 4, ∀ i, e (Ls i) < e (u j)) ∧
      (∀ j : Fin 4, ∀ i, e (u j) < e (Rs i))
  · have hex_inv : ∃ a b : Fin 4, a < b ∧ e (u b) < e (u a) := by
      by_contra hall; push Not at hall
      have hinc4 : ∀ a b : Fin 4, a < b → e (u a) < e (u b) := fun a b hab =>
        lt_of_le_of_ne (hall a b hab) (hinj.ne (hu.injective.ne hab.ne))
      exact hns (Or.inl ⟨hinc4 0 1 (by decide), hinc4 1 2 (by decide), hinc4 2 3 (by decide)⟩)
    obtain ⟨a, b, hab, heba⟩ := hex_inv
    apply perm_generated_by_adj_swaps H h1 hmul
    intro k hk
    let xs : Fin n → ℚ := fun i =>
      if i.val < k then Ls i
      else if i.val = k then u a
      else if i.val = k + 1 then u b
      else Rs ⟨i.val - 2, by omega⟩
    have hxs : StrictMono xs := fun i j hij => by
      have ha0 : u 0 ≤ u a := hu.monotone (Fin.zero_le a)
      have hb0 : u 0 ≤ u b := hu.monotone (Fin.zero_le b)
      have ha3 : u a ≤ u 3 := hu.monotone (Fin.le_last a)
      have hb3 : u b ≤ u 3 := hu.monotone (Fin.le_last b)
      dsimp [xs]
      by_cases hi1 : i.val < k <;> by_cases hj1 : j.val < k
      · simp only [hi1, hj1, ↓reduceIte]; exact hLs hij
      · simp only [hi1, hj1, ↓reduceIte]
        by_cases hj2 : j.val = k
        · simp only [hj2, ↓reduceIte]; exact (hLu _).trans_le ha0
        · by_cases hj3 : j.val = k + 1
          · simp only [hj2, ↓reduceIte]; simp only [hj3, ↓reduceIte]; exact (hLu _).trans_le hb0
          · simp only [hj2, hj3, ↓reduceIte]
            exact ((hLu _).trans_le ha0).trans (ha3.trans_lt (huR _))
      · omega
      · simp only [hi1, hj1, ↓reduceIte]
        by_cases hi2 : i.val = k
        · simp only [hi2, ↓reduceIte]
          have hj2 : ¬j.val = k := by omega
          by_cases hj3 : j.val = k + 1
          · simp only [hj2, ↓reduceIte]; simp only [hj3, ↓reduceIte]; exact hu hab
          · simp only [hj2, hj3, ↓reduceIte]; exact ha3.trans_lt (huR _)
        · by_cases hi3 : i.val = k + 1
          · simp only [hi2, ↓reduceIte]; simp only [hi3, ↓reduceIte]
            have hj2 : ¬j.val = k := by omega
            have hj3 : ¬j.val = k + 1 := by omega
            simp only [hj2, hj3, ↓reduceIte]; exact hb3.trans_lt (huR _)
          · have hj2 : ¬j.val = k := by omega
            have hj3 : ¬j.val = k + 1 := by omega
            simp only [hi2, hi3, hj2, hj3, ↓reduceIte]
            exact hRs (Fin.mk_lt_mk.mpr (by omega))
    refine hreal xs _ hxs fun i j => ?_
    let sw := Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩
    have hsw_val : ∀ t : Fin n, (sw t).val =
        if t.val = k then k + 1 else if t.val = k + 1 then k else t.val :=
          fun t => swap_fin_val _ _ t
    change e (xs i) < e (xs j) ↔ (sw i).val < (sw j).val
    rw [hsw_val i, hsw_val j]; dsimp [xs]
    have hLR : ∀ x y : Fin n, e (Ls x) < e (Rs y) := fun x y =>
      (hall_g0.1 a x).trans (hall_g0.2 a y)
    by_cases hi1 : i.val < k <;> by_cases hj1 : j.val < k
    · simp only [hi1, hj1, show i.val ≠ k by omega, show i.val ≠ k + 1 by omega,
        show j.val ≠ k by omega, show j.val ≠ k + 1 by omega, ↓reduceIte]
      exact ⟨fun h => hLm.lt_iff_lt.mp h, fun h => hLm h⟩
    · simp only [hi1, hj1, show i.val ≠ k by omega, show i.val ≠ k + 1 by omega, ↓reduceIte]
      split_ifs
      · exact iff_of_true (hall_g0.1 a _) (by omega)
      · exact iff_of_true (hall_g0.1 b _) (by omega)
      · exact iff_of_true (hLR _ _) (by omega)
    · simp only [hi1, hj1, show j.val ≠ k by omega, show j.val ≠ k + 1 by omega, ↓reduceIte]
      split_ifs
      · exact iff_of_false (hall_g0.1 a _).not_gt (by omega)
      · exact iff_of_false (hall_g0.1 b _).not_gt (by omega)
      · exact iff_of_false (hLR _ _).not_gt (by omega)
    · simp only [hi1, hj1, ↓reduceIte]
      by_cases hi2 : i.val = k <;> by_cases hj2 : j.val = k
      · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · simp only [hi2, hj2, ↓reduceIte]
        by_cases hj3 : j.val = k + 1
        · simp only [hj3, ↓reduceIte]; exact iff_of_false heba.not_gt (by omega)
        · simp only [hj3, ↓reduceIte]; exact iff_of_true (hall_g0.2 a _) (by omega)
      · simp only [hi2, hj2, ↓reduceIte]
        by_cases hi3 : i.val = k + 1
        · simp only [hi3, ↓reduceIte]; exact iff_of_true heba (by omega)
        · simp only [hi3, ↓reduceIte]; exact iff_of_false (hall_g0.2 a _).not_gt (by omega)
      · simp only [hi2, hj2, ↓reduceIte]
        by_cases hi3 : i.val = k + 1 <;> by_cases hj3 : j.val = k + 1
        · simp only [hi3, hj3, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        · simp only [hi3, hj3, ↓reduceIte]; exact iff_of_true (hall_g0.2 b _) (by omega)
        · simp only [hi3, hj3, ↓reduceIte]; exact iff_of_false (hall_g0.2 b _).not_gt (by omega)
        · simp only [hi3, hj3, ↓reduceIte]
          exact ⟨fun h => by have hv : i.val - 2 < j.val - 2 := hRm.lt_iff_lt.mp h; omega,
            fun h => hRm (Fin.mk_lt_mk.mpr (by omega))⟩
  · have hcyc_in : cycPerm n ∈ H := by
      have hor : (∃ j : Fin 4, ∀ i, e (u j) < e (Ls i)) ∨
          (∃ j : Fin 4, ∀ i, e (Rs i) < e (u j)) := by
        by_contra hnone; push Not at hnone
        apply hall_g0
        exact ⟨fun j => (hLg j).resolve_right fun h => by
            obtain ⟨i, hi⟩ := hnone.1 j; exact hi.not_gt (h i),
          fun j => (hRg j).resolve_left fun h => by
            obtain ⟨i, hi⟩ := hnone.2 j; exact hi.not_gt (h i)⟩
      rcases hor with ⟨j, hj⟩ | ⟨j, hj⟩
      · let xs : Fin n → ℚ := fun i =>
          if h : i.val < n - 1 then Ls ⟨i.val, by omega⟩ else u j
        have hxs : StrictMono xs := fun a b hab => by
          dsimp [xs]; split_ifs
          · exact hLs (Fin.mk_lt_mk.mpr hab)
          · exact (hLu _).trans_le (hu.monotone (Fin.zero_le j))
          · omega
          · omega
        refine hreal xs (cycPerm n) hxs fun a b => ?_
        have hval : ∀ t : Fin n, (cycPerm n t).val = if t.val < n - 1 then t.val + 1 else 0 :=
          fun t => by
            change (t.val + 1) % n = _
            split_ifs with h
            · exact Nat.mod_eq_of_lt (by omega)
            · rw [show t.val + 1 = n by omega, Nat.mod_self]
        change e (xs a) < e (xs b) ↔ (cycPerm n a).val < (cycPerm n b).val
        rw [hval a, hval b]; dsimp [xs]
        split_ifs
        · exact ⟨fun h => by have := hLm.lt_iff_lt.mp h; omega,
            fun h => hLm (Fin.mk_lt_mk.mpr (by omega))⟩
        · exact iff_of_false (hj _).not_gt (by omega)
        · exact iff_of_true (hj _) (by omega)
        · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · let xs : Fin n → ℚ := fun i =>
          if i.val = 0 then u j else Rs ⟨i.val - 1, by omega⟩
        have hxs : StrictMono xs := fun a b hab => by
          dsimp [xs]; split_ifs
          · omega
          · exact (hu.monotone (Fin.le_last j)).trans_lt (huR _)
          · omega
          · exact hRs (Fin.mk_lt_mk.mpr (by omega))
        have hinv_mem : (cycPerm n)⁻¹ ∈ H := by
          refine hreal xs (cycPerm n)⁻¹ hxs fun a b => ?_
          have hval : ∀ t : Fin n, ((cycPerm n)⁻¹ t).val = if t.val = 0 then n - 1 else t.val - 1 :=
            fun t => by
              change (t.val + n - 1) % n = _
              split_ifs with h
              · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
              · rw [show t.val + n - 1 = (t.val - 1) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
          change e (xs a) < e (xs b) ↔ ((cycPerm n)⁻¹ a).val < ((cycPerm n)⁻¹ b).val
          rw [hval a, hval b]; dsimp [xs]
          split_ifs
          · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
          · exact iff_of_false (hj _).not_gt (by omega)
          · exact iff_of_true (hj _) (by omega)
          · exact ⟨fun h => by have := hRm.lt_iff_lt.mp h; omega,
              fun h => hRm (Fin.mk_lt_mk.mpr (by omega))⟩
        simpa using hinv _ hinv_mem
    have hne_c : ∀ j : Fin 4, e (u j) ≠ e (Ls ⟨0, by omega⟩) := fun j heq =>
      (hLu ⟨0, by omega⟩).not_ge ((hu.monotone (Fin.zero_le j)).trans_eq (hinj heq))
    have htri := sep_violation_pattern_trichotomy hns (hinj.comp hu.injective) hne_c
    have hgap_all : ∀ (j : Fin 4) (i : Fin n),
        (e (u j) < e (Ls ⟨0, by omega⟩) → e (u j) < e (Ls i)) ∧
        (e (Ls ⟨0, by omega⟩) < e (u j) → e (Ls i) < e (u j)) := fun j i => by
      rcases hLg j with hall | hall
      · exact ⟨fun h => absurd (hall ⟨0, by omega⟩) h.not_gt, fun _ => hall i⟩
      · exact ⟨fun _ => hall i, fun h => absurd (hall ⟨0, by omega⟩) h.not_gt⟩
    rcases htri with ⟨a, b, hab, hside, heba⟩ | ⟨a, b, c, hab, hbc, heac, hecL, hLb⟩ |
        ⟨a, b, c, hab, hbc, hebL, hLa, heac⟩
    · let xs : Fin n → ℚ := fun i =>
        if i.val < n - 2 then Ls i else if i.val = n - 2 then u a else u b
      have hxs : StrictMono xs := fun i j hij => by
        dsimp [xs]; split_ifs
        · exact hLs (Fin.mk_lt_mk.mpr hij)
        · exact (hLu _).trans_le (hu.monotone (Fin.zero_le a))
        · exact (hLu _).trans_le (hu.monotone (Fin.zero_le b))
        · omega
        · omega
        · exact hu hab
        · omega
        · omega
        · omega
      rcases hside with ⟨haL, hbL⟩ | ⟨hLa, hLb⟩
      · let π := cycPerm n * cycPerm n * Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩
        have hπ_in : π ∈ H := by
          refine hreal xs π hxs fun i j => ?_
          have hval : ∀ t : Fin n, (π t).val =
              if t.val < n - 2 then t.val + 2 else if t.val = n - 2 then 1 else 0 := fun t => by
            simp only [π, Equiv.Perm.mul_apply, cycPerm_val, swap_fin_val]
            have ht := t.isLt; split_ifs <;> omega
          change e (xs i) < e (xs j) ↔ (π i).val < (π j).val
          rw [hval i, hval j]; dsimp [xs]
          by_cases hi1 : i.val < n - 2 <;> by_cases hj1 : j.val < n - 2
          · simp only [hi1, hj1, ↓reduceIte]
            exact ⟨fun h => by have := hLm.lt_iff_lt.mp h; omega,
              fun h => hLm (Fin.mk_lt_mk.mpr (by omega))⟩
          · simp only [hi1, hj1, ↓reduceIte]
            split_ifs
            · exact iff_of_false ((hgap_all a _).1 haL).not_gt (by omega)
            · exact iff_of_false ((hgap_all b _).1 hbL).not_gt (by omega)
          · simp only [hi1, hj1, ↓reduceIte]
            split_ifs
            · exact iff_of_true ((hgap_all a _).1 haL) (by omega)
            · exact iff_of_true ((hgap_all b _).1 hbL) (by omega)
          · simp only [hi1, hj1, ↓reduceIte]
            by_cases hi2 : i.val = n - 2 <;> by_cases hj2 : j.val = n - 2
            · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
            · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_false heba.not_gt (by omega)
            · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_true heba (by omega)
            · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        have hsw_in : Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ ∈ H := by
          have heq : (cycPerm n)⁻¹ * ((cycPerm n)⁻¹ * π) =
              Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ := by dsimp [π]; group
          exact heq ▸ hmul _ (hinv _ hcyc_in) _ (hmul _ (hinv _ hcyc_in) _ hπ_in)
        exact perm_generated_by_cyc_and_one_swap H h1 hmul hinv hcyc_in hsw_in (by dsimp; omega)
      · have hsw_in : Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ ∈ H := by
          refine hreal xs _ hxs fun i j => ?_
          have hval : ∀ t : Fin n,
              (Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ t).val =
              if t.val < n - 2 then t.val else if t.val = n - 2 then n - 1 else n - 2 := fun t => by
            rw [swap_fin_val]; have ht := t.isLt; dsimp; split_ifs <;> omega
          change e (xs i) < e (xs j) ↔
            (Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ i).val <
            (Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ j).val
          rw [hval i, hval j]; dsimp [xs]
          by_cases hi1 : i.val < n - 2 <;> by_cases hj1 : j.val < n - 2
          · simp only [hi1, hj1, ↓reduceIte]
            exact ⟨fun h => by have := hLm.lt_iff_lt.mp h; omega,
              fun h => hLm (Fin.mk_lt_mk.mpr (by omega))⟩
          · simp only [hi1, hj1, ↓reduceIte]
            split_ifs
            · exact iff_of_true ((hgap_all a _).2 hLa) (by omega)
            · exact iff_of_true ((hgap_all b _).2 hLb) (by omega)
          · simp only [hi1, hj1, ↓reduceIte]
            split_ifs
            · exact iff_of_false ((hgap_all a _).2 hLa).not_gt (by omega)
            · exact iff_of_false ((hgap_all b _).2 hLb).not_gt (by omega)
          · simp only [hi1, hj1, ↓reduceIte]
            by_cases hi2 : i.val = n - 2 <;> by_cases hj2 : j.val = n - 2
            · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
            · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_false heba.not_gt (by omega)
            · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_true heba (by omega)
            · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        exact perm_generated_by_cyc_and_one_swap H h1 hmul hinv hcyc_in hsw_in (by dsimp; omega)
    · have haL : e (u a) < e (Ls ⟨0, by omega⟩) := heac.trans hecL
      let xs : Fin n → ℚ := fun i =>
        if i.val < n - 3 then Ls i
        else if i.val = n - 3 then u a else if i.val = n - 2 then u b else u c
      have hxs : StrictMono xs := fun i j hij => by
        dsimp [xs]
        by_cases hi1 : i.val < n - 3 <;> by_cases hj1 : j.val < n - 3
        · simp only [hi1, hj1, ↓reduceIte]; exact hLs hij
        · simp only [hi1, hj1, ↓reduceIte]
          split_ifs <;> exact (hLu _).trans_le (hu.monotone (Fin.zero_le _))
        · omega
        · simp only [hi1, hj1, ↓reduceIte]
          by_cases hi2 : i.val = n - 3
          · have hj2 : ¬j.val = n - 3 := by omega
            simp only [hi2, hj2, ↓reduceIte]
            split_ifs
            · exact hu hab
            · exact hu (hab.trans hbc)
          · have hi3 : i.val = n - 2 := by omega
            have hj2 : ¬j.val = n - 3 := by omega
            have hj3 : ¬j.val = n - 2 := by omega
            simp only [hi2, hj2, hj3, ↓reduceIte]; simp only [hi3, ↓reduceIte]; exact hu hbc
      let π := cycPerm n * cycPerm n * Equiv.swap (⟨n - 3, by omega⟩ : Fin n) ⟨n - 2, by omega⟩
      have hπ_in : π ∈ H := by
        refine hreal xs π hxs fun i j => ?_
        have hval : ∀ t : Fin n, (π t).val =
            if t.val < n - 3 then t.val + 2 else if t.val = n - 3 then 0
            else if t.val = n - 2 then n - 1 else 1 := fun t => by
          simp only [π, Equiv.Perm.mul_apply, cycPerm_val, swap_fin_val]
          have ht := t.isLt; split_ifs <;> omega
        change e (xs i) < e (xs j) ↔ (π i).val < (π j).val
        rw [hval i, hval j]; dsimp [xs]
        by_cases hi1 : i.val < n - 3 <;> by_cases hj1 : j.val < n - 3
        · simp only [hi1, hj1, ↓reduceIte]
          exact ⟨fun h => by have := hLm.lt_iff_lt.mp h; omega,
            fun h => hLm (Fin.mk_lt_mk.mpr (by omega))⟩
        · simp only [hi1, hj1, ↓reduceIte]
          split_ifs
          · exact iff_of_false ((hgap_all a _).1 haL).not_gt (by omega)
          · exact iff_of_true ((hgap_all b _).2 hLb) (by omega)
          · exact iff_of_false ((hgap_all c _).1 hecL).not_gt (by omega)
        · simp only [hi1, hj1, ↓reduceIte]
          split_ifs
          · exact iff_of_true ((hgap_all a _).1 haL) (by omega)
          · exact iff_of_false ((hgap_all b _).2 hLb).not_gt (by omega)
          · exact iff_of_true ((hgap_all c _).1 hecL) (by omega)
        · simp only [hi1, hj1, ↓reduceIte]
          by_cases hi2 : i.val = n - 3 <;> by_cases hj2 : j.val = n - 3
          · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
          · simp only [hi2, hj2, ↓reduceIte]
            split_ifs
            · exact iff_of_true (haL.trans hLb) (by omega)
            · exact iff_of_true heac (by omega)
          · simp only [hi2, hj2, ↓reduceIte]
            split_ifs
            · exact iff_of_false (haL.trans hLb).not_gt (by omega)
            · exact iff_of_false heac.not_gt (by omega)
          · simp only [hi2, hj2, ↓reduceIte]
            by_cases hi3 : i.val = n - 2 <;> by_cases hj3 : j.val = n - 2
            · simp only [hi3, hj3, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
            · simp only [hi3, hj3, ↓reduceIte]
              exact iff_of_false (hecL.trans hLb).not_gt (by omega)
            · simp only [hi3, hj3, ↓reduceIte]; exact iff_of_true (hecL.trans hLb) (by omega)
            · simp only [hi3, hj3, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      have hsw_in : Equiv.swap (⟨n - 3, by omega⟩ : Fin n) ⟨n - 2, by omega⟩ ∈ H := by
        have heq : (cycPerm n)⁻¹ * ((cycPerm n)⁻¹ * π) =
            Equiv.swap (⟨n - 3, by omega⟩ : Fin n) ⟨n - 2, by omega⟩ := by dsimp [π]; group
        exact heq ▸ hmul _ (hinv _ hcyc_in) _ (hmul _ (hinv _ hcyc_in) _ hπ_in)
      exact perm_generated_by_cyc_and_one_swap H h1 hmul hinv hcyc_in hsw_in (by dsimp; omega)
    · have hLc : e (Ls ⟨0, by omega⟩) < e (u c) := hLa.trans heac
      let xs : Fin n → ℚ := fun i =>
        if i.val < n - 3 then Ls i
        else if i.val = n - 3 then u a else if i.val = n - 2 then u b else u c
      have hxs : StrictMono xs := fun i j hij => by
        dsimp [xs]
        by_cases hi1 : i.val < n - 3 <;> by_cases hj1 : j.val < n - 3
        · simp only [hi1, hj1, ↓reduceIte]; exact hLs hij
        · simp only [hi1, hj1, ↓reduceIte]
          split_ifs <;> exact (hLu _).trans_le (hu.monotone (Fin.zero_le _))
        · omega
        · simp only [hi1, hj1, ↓reduceIte]
          by_cases hi2 : i.val = n - 3
          · have hj2 : ¬j.val = n - 3 := by omega
            simp only [hi2, hj2, ↓reduceIte]
            split_ifs
            · exact hu hab
            · exact hu (hab.trans hbc)
          · have hi3 : i.val = n - 2 := by omega
            have hj2 : ¬j.val = n - 3 := by omega
            have hj3 : ¬j.val = n - 2 := by omega
            simp only [hi2, hj2, hj3, ↓reduceIte]; simp only [hi3, ↓reduceIte]; exact hu hbc
      let π := cycPerm n * Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩
      have hπ_in : π ∈ H := by
        refine hreal xs π hxs fun i j => ?_
        have hval : ∀ t : Fin n, (π t).val =
            if t.val < n - 3 then t.val + 1 else if t.val = n - 3 then n - 2
            else if t.val = n - 2 then 0 else n - 1 := fun t => by
          simp only [π, Equiv.Perm.mul_apply, cycPerm_val, swap_fin_val]
          have ht := t.isLt; split_ifs <;> omega
        change e (xs i) < e (xs j) ↔ (π i).val < (π j).val
        rw [hval i, hval j]; dsimp [xs]
        by_cases hi1 : i.val < n - 3 <;> by_cases hj1 : j.val < n - 3
        · simp only [hi1, hj1, ↓reduceIte]
          exact ⟨fun h => by have := hLm.lt_iff_lt.mp h; omega,
            fun h => hLm (Fin.mk_lt_mk.mpr (by omega))⟩
        · simp only [hi1, hj1, ↓reduceIte]
          split_ifs
          · exact iff_of_true ((hgap_all a _).2 hLa) (by omega)
          · exact iff_of_false ((hgap_all b _).1 hebL).not_gt (by omega)
          · exact iff_of_true ((hgap_all c _).2 hLc) (by omega)
        · simp only [hi1, hj1, ↓reduceIte]
          split_ifs
          · exact iff_of_false ((hgap_all a _).2 hLa).not_gt (by omega)
          · exact iff_of_true ((hgap_all b _).1 hebL) (by omega)
          · exact iff_of_false ((hgap_all c _).2 hLc).not_gt (by omega)
        · simp only [hi1, hj1, ↓reduceIte]
          by_cases hi2 : i.val = n - 3 <;> by_cases hj2 : j.val = n - 3
          · simp only [hi2, hj2, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
          · simp only [hi2, hj2, ↓reduceIte]
            split_ifs
            · exact iff_of_false (hebL.trans hLa).not_gt (by omega)
            · exact iff_of_true heac (by omega)
          · simp only [hi2, hj2, ↓reduceIte]
            split_ifs
            · exact iff_of_true (hebL.trans hLa) (by omega)
            · exact iff_of_false heac.not_gt (by omega)
          · simp only [hi2, hj2, ↓reduceIte]
            by_cases hi3 : i.val = n - 2 <;> by_cases hj3 : j.val = n - 2
            · simp only [hi3, hj3, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
            · simp only [hi3, hj3, ↓reduceIte]; exact iff_of_true (hebL.trans hLc) (by omega)
            · simp only [hi3, hj3, ↓reduceIte]
              exact iff_of_false (hebL.trans hLc).not_gt (by omega)
            · simp only [hi3, hj3, ↓reduceIte]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      have hsw_in : Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ ∈ H := by
        have heq : (cycPerm n)⁻¹ * π =
            Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ := by dsimp [π]; group
        exact heq ▸ hmul _ (hinv _ hcyc_in) _ hπ_in
      exact perm_generated_by_cyc_and_one_swap H h1 hmul hinv hcyc_in hsw_in (by dsimp; omega)

private theorem perm_gen_inc_dec {n : ℕ} (hn : 4 ≤ n) (H : Set (Equiv.Perm (Fin n)))
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hinv : ∀ a ∈ H, a⁻¹ ∈ H)
    {Ls Rs : Fin n → ℚ} (hLs : StrictMono Ls) (hRs : StrictMono Rs)
    (hLR_dom : ∀ i j, Ls i < Rs j)
    {e : ℚ → ℚ}
    (hreal : ∀ (xs : Fin n → ℚ) (π : Equiv.Perm (Fin n)), StrictMono xs →
      (∀ i j, e (xs i) < e (xs j) ↔ π i < π j) → π ∈ H)
    (hLm : StrictMono (e ∘ Ls)) (hRa : StrictAnti (e ∘ Rs))
    (hLR : (∀ i j, e (Ls i) < e (Rs j)) ∨ (∀ i j, e (Rs j) < e (Ls i))) :
    ∀ π : Equiv.Perm (Fin n), π ∈ H := by
  let _ : NeZero n := ⟨by omega⟩
  have hrev_in : revPerm n ∈ H := by
    refine hreal Rs (revPerm n) hRs fun i j => ?_
    change e (Rs i) < e (Rs j) ↔ n - 1 - i.val < n - 1 - j.val
    rcases lt_trichotomy i j with h | rfl | h
    · exact iff_of_false (hRa h).not_gt (by omega)
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact iff_of_true (hRa h) (by omega)
  rcases hLR with hLltR | hRltL
  · let xs1 : Fin n → ℚ := fun i =>
      if i.val = 0 then Ls ⟨0, by omega⟩ else Rs ⟨i.val - 1, by omega⟩
    have hxs1 : StrictMono xs1 := fun i j hij => by
      dsimp [xs1]; split_ifs
      · omega
      · exact hLR_dom _ _
      · omega
      · exact hRs (Fin.mk_lt_mk.mpr (by omega))
    let π1 := revPerm n * (cycPerm n)⁻¹
    have hπ1_in : π1 ∈ H := by
      refine hreal xs1 π1 hxs1 fun i j => ?_
      have hval : ∀ t : Fin n, (π1 t).val = if t.val = 0 then 0 else n - t.val := fun t => by
        dsimp [π1, revPerm, cycPerm]
        split_ifs with h
        · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show t.val + n - 1 = (t.val - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
      change e (xs1 i) < e (xs1 j) ↔ (π1 i).val < (π1 j).val
      rw [hval i, hval j]; dsimp [xs1]
      split_ifs
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact iff_of_true (hLltR _ _) (by omega)
      · exact iff_of_false (hLltR _ _).not_gt (by omega)
      · rcases lt_trichotomy i j with h | rfl | h
        · exact iff_of_false (hRa (Fin.mk_lt_mk.mpr (by omega))).not_gt (by omega)
        · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        · exact iff_of_true (hRa (Fin.mk_lt_mk.mpr (by omega))) (by omega)
    have hcyc_in : cycPerm n ∈ H := by
      have heq : (revPerm n * π1)⁻¹ = cycPerm n := by
        dsimp [π1]; rw [← mul_assoc, revPerm_mul_self, one_mul, inv_inv]
      exact heq ▸ hinv _ (hmul _ hrev_in _ hπ1_in)
    let xs2 : Fin n → ℚ := fun i =>
      if h : i.val < 2 then Ls ⟨i.val, by omega⟩ else Rs ⟨i.val - 2, by omega⟩
    have hxs2 : StrictMono xs2 := fun i j hij => by
      dsimp [xs2]; split_ifs
      · exact hLs (Fin.mk_lt_mk.mpr hij)
      · exact hLR_dom _ _
      · omega
      · exact hRs (Fin.mk_lt_mk.mpr (by omega))
    let π2 := revPerm n * (cycPerm n)⁻¹ * (cycPerm n)⁻¹ *
      Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
    have hπ2_in : π2 ∈ H := by
      refine hreal xs2 π2 hxs2 fun i j => ?_
      have hval : ∀ t : Fin n, (π2 t).val = if t.val < 2 then t.val else n + 1 - t.val :=
        fun t => by
        have ht := t.isLt
        simp only [π2, Equiv.Perm.mul_apply, revPerm_val, cycPerm_inv_val, swap_fin_val]
        by_cases h0 : t.val = 0
        · simp [h0]
        · by_cases h1' : t.val = 1
          · simp [h1', show n - 1 ≠ 0 by omega]; omega
          · have hge2 : ¬t.val < 2 := by omega
            have ht1 : ¬t.val - 1 = 0 := by omega
            simp only [h0, h1', hge2, ht1, ↓reduceIte]; omega
      change e (xs2 i) < e (xs2 j) ↔ (π2 i).val < (π2 j).val
      rw [hval i, hval j]; dsimp [xs2]
      split_ifs
      · exact ⟨fun h => by have := hLm.lt_iff_lt.mp h; omega,
          fun h => hLm (Fin.mk_lt_mk.mpr (by omega))⟩
      · exact iff_of_true (hLltR _ _) (by omega)
      · exact iff_of_false (hLltR _ _).not_gt (by omega)
      · rcases lt_trichotomy i j with h | rfl | h
        · exact iff_of_false (hRa (Fin.mk_lt_mk.mpr (by omega))).not_gt (by omega)
        · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        · exact iff_of_true (hRa (Fin.mk_lt_mk.mpr (by omega))) (by omega)
    have hsw_in : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ∈ H := by
      have heq : cycPerm n * (cycPerm n * (revPerm n * π2)) =
          Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ := by
        dsimp [π2]
        calc cycPerm n * (cycPerm n * (revPerm n * (revPerm n * (cycPerm n)⁻¹ *
                (cycPerm n)⁻¹ * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)))
            = cycPerm n * (cycPerm n * ((revPerm n * revPerm n) * (cycPerm n)⁻¹ *
                (cycPerm n)⁻¹ * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) := by group
          _ = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by rw [revPerm_mul_self]; group
      exact heq ▸ hmul _ hcyc_in _ (hmul _ hcyc_in _ (hmul _ hrev_in _ hπ2_in))
    exact perm_generated_by_cyc_and_one_swap H h1 hmul hinv hcyc_in hsw_in (by dsimp)
  · let xs1 : Fin n → ℚ := fun i =>
      if h : i.val < n - 1 then Ls ⟨i.val, by omega⟩ else Rs ⟨0, by omega⟩
    have hxs1 : StrictMono xs1 := fun i j hij => by
      dsimp [xs1]; split_ifs
      · exact hLs (Fin.mk_lt_mk.mpr hij)
      · exact hLR_dom _ _
      · omega
      · omega
    have hcyc_in : cycPerm n ∈ H := by
      refine hreal xs1 (cycPerm n) hxs1 fun i j => ?_
      have hval : ∀ t : Fin n, (cycPerm n t).val = if t.val < n - 1 then t.val + 1 else 0 :=
        fun t => by
        rw [cycPerm_val]; have ht := t.isLt; split_ifs <;> omega
      change e (xs1 i) < e (xs1 j) ↔ (cycPerm n i).val < (cycPerm n j).val
      rw [hval i, hval j]; dsimp [xs1]
      split_ifs
      · exact ⟨fun h => by have := hLm.lt_iff_lt.mp h; omega,
          fun h => hLm (Fin.mk_lt_mk.mpr (by omega))⟩
      · exact iff_of_false (hRltL _ _).not_gt (by omega)
      · exact iff_of_true (hRltL _ _) (by omega)
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    let xs2 : Fin n → ℚ := fun i =>
      if i.val < n - 2 then Ls i else Rs ⟨i.val - (n - 2), by omega⟩
    have hxs2 : StrictMono xs2 := fun i j hij => by
      dsimp [xs2]; split_ifs
      · exact hLs (Fin.mk_lt_mk.mpr hij)
      · exact hLR_dom _ _
      · omega
      · exact hRs (Fin.mk_lt_mk.mpr (by omega))
    let π2 := cycPerm n * cycPerm n * Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩
    have hπ2_in : π2 ∈ H := by
      refine hreal xs2 π2 hxs2 fun i j => ?_
      have hval : ∀ t : Fin n, (π2 t).val =
          if t.val < n - 2 then t.val + 2 else if t.val = n - 2 then 1 else 0 := fun t => by
        simp only [π2, Equiv.Perm.mul_apply, cycPerm_val, swap_fin_val]
        have ht := t.isLt; split_ifs <;> omega
      change e (xs2 i) < e (xs2 j) ↔ (π2 i).val < (π2 j).val
      rw [hval i, hval j]; dsimp [xs2]
      by_cases hi1 : i.val < n - 2 <;> by_cases hj1 : j.val < n - 2
      · simp only [hi1, hj1, ↓reduceIte]
        exact ⟨fun h => by have := hLm.lt_iff_lt.mp h; omega,
          fun h => hLm (Fin.mk_lt_mk.mpr (by omega))⟩
      · simp only [hi1, hj1, ↓reduceIte]
        split_ifs
        · exact iff_of_false (hRltL _ _).not_gt (by omega)
        · exact iff_of_false (hRltL _ _).not_gt (by omega)
      · simp only [hi1, hj1, ↓reduceIte]
        split_ifs
        · exact iff_of_true (hRltL _ _) (by omega)
        · exact iff_of_true (hRltL _ _) (by omega)
      · simp only [hi1, hj1, ↓reduceIte]
        by_cases hi2 : i.val = n - 2 <;> by_cases hj2 : j.val = n - 2
        · simp only [hi2, hj2, ↓reduceIte]
          exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        · simp only [hi2, hj2, ↓reduceIte]
          exact iff_of_false (hRa (Fin.mk_lt_mk.mpr (by omega))).not_gt (by omega)
        · simp only [hi2, hj2, ↓reduceIte]
          exact iff_of_true (hRa (Fin.mk_lt_mk.mpr (by omega))) (by omega)
        · simp only [hi2, hj2, ↓reduceIte]
          have hi3 : i.val = n - 1 := by omega
          have hj3 : j.val = n - 1 := by omega
          simp only [hi3, hj3]
          exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    have hsw_in : Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ ∈ H := by
      have heq : (cycPerm n)⁻¹ * ((cycPerm n)⁻¹ * π2) =
          Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ := by dsimp [π2]; group
      exact heq ▸ hmul _ (hinv _ hcyc_in) _ (hmul _ (hinv _ hcyc_in) _ hπ2_in)
    exact perm_generated_by_cyc_and_one_swap H h1 hmul hinv hcyc_in hsw_in (by dsimp; omega)

private theorem realizes_all_perms_of_not_relSep {L : Language.{u, v}} [L.IsRelational]
    [L.Structure ℚ] [IsTemporalStructure L]
    (hinj_all : ∀ e : ℚ → ℚ, IsEndP L e → Function.Injective e)
    {e₀ : ℚ → ℚ} (he₀ : IsEndP L e₀) {u : Fin 4 → ℚ} (hu : StrictMono u)
    (hnsep : ¬(![e₀ (u 0), e₀ (u 2), e₀ (u 1), e₀ (u 3)] ∈ relSep)) :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), ∃ f : ℚ → ℚ, IsEndP L f ∧ RealizesPerm f π := by
  have hge4 : ∀ (n : ℕ), 4 ≤ n → ∀ π : Equiv.Perm (Fin n),
      ∃ f : ℚ → ℚ, IsEndP L f ∧ RealizesPerm f π := by
    intro n hn
    let H : Set (Equiv.Perm (Fin n)) := {π | ∃ f : ℚ → ℚ, IsEndP L f ∧ RealizesPerm f π}
    have h1 : (1 : Equiv.Perm (Fin n)) ∈ H := ⟨id, isEndP_id L, realizesPerm_id⟩
    have hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := fun a ⟨fa, hfa, ha⟩ b ⟨fb, hfb, hb⟩ =>
      realizesPerm_mul hfb hfa hb ha
    have hinv : ∀ a ∈ H, a⁻¹ ∈ H := fun a ha => realizesPerm_inv ha
    let m : ℕ := 2 * n
    let baseL : ℚ := u 0 - (16 * (m * m) + 17 : ℚ)
    let baseR : ℚ := u 3 + 1
    obtain ⟨Lpts, hLmono, hLbnd, hLdir, hLgap⟩ := exists_monotone_in_gap m e₀
      (hinj_all e₀ he₀) u baseL fun k j => by
        have hu0j : u 0 ≤ u j := hu.monotone (Fin.zero_le j)
        have hk : (k.val : ℚ) < (16 * (m * m) + 16 : ℚ) := by exact_mod_cast k.isLt
        dsimp [baseL]; linarith
    obtain ⟨Rpts, hRmono, hRbnd, hRdir, hRgap⟩ := exists_monotone_in_gap m e₀
      (hinj_all e₀ he₀) u baseR fun k j => by
        have huj3 : u j ≤ u 3 := hu.monotone (Fin.le_last j)
        have hk : (0 : ℚ) ≤ (k.val : ℚ) := Nat.cast_nonneg _
        dsimp [baseR]; linarith
    have hL_lt_u : ∀ i, Lpts i < u 0 := fun i => by
      have := (hLbnd i).2; dsimp [baseL] at this; linarith
    have hu_lt_R : ∀ i, u 3 < Rpts i := fun i => by
      have := (hRbnd i).1; dsimp [baseR] at this; linarith
    have hsplit_LR : ∃ (Ls Rs : Fin n → ℚ),
        StrictMono Ls ∧ StrictMono Rs ∧ (∀ i, Ls i < u 0) ∧ (∀ i, u 3 < Rs i) ∧
        ((StrictMono (e₀ ∘ Ls) ∧ StrictMono (e₀ ∘ Rs)) ∨
         (StrictMono (e₀ ∘ Ls) ∧ StrictAnti (e₀ ∘ Rs)) ∨
         (StrictAnti (e₀ ∘ Ls) ∧ StrictMono (e₀ ∘ Rs)) ∨
         (StrictAnti (e₀ ∘ Ls) ∧ StrictAnti (e₀ ∘ Rs))) ∧
        (∀ j : Fin 4, (∀ i, e₀ (Ls i) < e₀ (u j)) ∨ (∀ i, e₀ (u j) < e₀ (Ls i))) ∧
        (∀ j : Fin 4, (∀ i, e₀ (Rs i) < e₀ (u j)) ∨ (∀ i, e₀ (u j) < e₀ (Rs i))) ∧
        ((∀ i j, e₀ (Ls i) < e₀ (Rs j)) ∨ (∀ i j, e₀ (Rs j) < e₀ (Ls i))) := by
      classical
      let mid : ℚ := e₀ (Lpts ⟨n, by omega⟩)
      let Rlo := Finset.univ.filter fun i : Fin (m + 1) => e₀ (Rpts i) < mid
      let Rhi := Finset.univ.filter fun i : Fin (m + 1) => mid < e₀ (Rpts i)
      have hne_mid : ∀ i : Fin (m + 1), e₀ (Rpts i) ≠ mid := fun i heq => by
        have h := hinj_all e₀ he₀ heq
        linarith [hL_lt_u ⟨n, by omega⟩, hu_lt_R i, hu (show (0 : Fin 4) < 3 by decide)]
      have hcard_sum : Rlo.card + Rhi.card = m + 1 := by
        rw [← Finset.card_union_of_disjoint]
        · have hun : Rlo ∪ Rhi = Finset.univ := by
            ext i; simp only [Rlo, Rhi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact iff_true_intro (lt_or_gt_of_ne (hne_mid i))
          rw [hun, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro i h1' h2'
          linarith [(Finset.mem_filter.mp h1').2, (Finset.mem_filter.mp h2').2]
      have hdir_restrict : ∀ (sL sR : Fin n → Fin (m + 1)), StrictMono sL → StrictMono sR →
          (StrictMono (e₀ ∘ (Lpts ∘ sL)) ∧ StrictMono (e₀ ∘ (Rpts ∘ sR))) ∨
          (StrictMono (e₀ ∘ (Lpts ∘ sL)) ∧ StrictAnti (e₀ ∘ (Rpts ∘ sR))) ∨
          (StrictAnti (e₀ ∘ (Lpts ∘ sL)) ∧ StrictMono (e₀ ∘ (Rpts ∘ sR))) ∨
          (StrictAnti (e₀ ∘ (Lpts ∘ sL)) ∧ StrictAnti (e₀ ∘ (Rpts ∘ sR))) := fun sL sR hsL hsR => by
        rcases hLdir with hLm | hLa <;> rcases hRdir with hRm | hRa
        · exact Or.inl ⟨hLm.comp hsL, hRm.comp hsR⟩
        · exact Or.inr (Or.inl ⟨hLm.comp hsL, hRa.comp_strictMono hsR⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hLa.comp_strictMono hsL, hRm.comp hsR⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hLa.comp_strictMono hsL, hRa.comp_strictMono hsR⟩))
      by_cases hlo : n ≤ Rlo.card
      · let listR := Rlo.sort (· ≤ ·)
        have hlenR : n ≤ listR.length := by rw [Finset.length_sort]; exact hlo
        let sR : Fin n → Fin (m + 1) := fun i => listR.get ⟨i.val, lt_of_lt_of_le i.isLt hlenR⟩
        have hsR : StrictMono sR := fun a b hab =>
          lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (Rlo.pairwise_sort (· ≤ ·)) hab)
            ((List.nodup_iff_injective_get.mp (Rlo.sort_nodup (· ≤ ·))).ne
              (fun h => hab.ne (Fin.ext (Fin.mk.inj h))))
        let sL : Fin n → Fin (m + 1) := fun i =>
          if _ : StrictMono (e₀ ∘ Lpts) then ⟨n + 1 + i.val, by omega⟩ else ⟨i.val, by omega⟩
        have hsL : StrictMono sL := fun a b hab => by
          dsimp [sL]; split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
        refine ⟨Lpts ∘ sL, Rpts ∘ sR, hLmono.comp hsL, hRmono.comp hsR,
          fun _ => hL_lt_u _, fun _ => hu_lt_R _, hdir_restrict sL sR hsL hsR,
          fun j => (hLgap j).imp (fun h _ => h _) (fun h _ => h _),
          fun j => (hRgap j).imp (fun h _ => h _) (fun h _ => h _), Or.inr fun i j => ?_⟩
        have hRj : e₀ (Rpts (sR j)) < mid :=
          (Finset.mem_filter.mp ((Rlo.mem_sort (· ≤ ·)).mp (List.get_mem listR _))).2
        have hLi : mid < e₀ (Lpts (sL i)) := by
          dsimp [sL, mid]; split_ifs with hLm
          · exact hLm (Fin.mk_lt_mk.mpr (by omega))
          · exact (hLdir.resolve_left hLm) (Fin.mk_lt_mk.mpr (by omega))
        exact hRj.trans hLi
      · have hhi : n ≤ Rhi.card := by omega
        let listR := Rhi.sort (· ≤ ·)
        have hlenR : n ≤ listR.length := by rw [Finset.length_sort]; exact hhi
        let sR : Fin n → Fin (m + 1) := fun i => listR.get ⟨i.val, lt_of_lt_of_le i.isLt hlenR⟩
        have hsR : StrictMono sR := fun a b hab =>
          lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (Rhi.pairwise_sort (· ≤ ·)) hab)
            ((List.nodup_iff_injective_get.mp (Rhi.sort_nodup (· ≤ ·))).ne
              (fun h => hab.ne (Fin.ext (Fin.mk.inj h))))
        let sL : Fin n → Fin (m + 1) := fun i =>
          if _ : StrictMono (e₀ ∘ Lpts) then ⟨i.val, by omega⟩ else ⟨n + 1 + i.val, by omega⟩
        have hsL : StrictMono sL := fun a b hab => by
          dsimp [sL]; split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
        refine ⟨Lpts ∘ sL, Rpts ∘ sR, hLmono.comp hsL, hRmono.comp hsR,
          fun _ => hL_lt_u _, fun _ => hu_lt_R _, hdir_restrict sL sR hsL hsR,
          fun j => (hLgap j).imp (fun h _ => h _) (fun h _ => h _),
          fun j => (hRgap j).imp (fun h _ => h _) (fun h _ => h _), Or.inl fun i j => ?_⟩
        have hRj : mid < e₀ (Rpts (sR j)) :=
          (Finset.mem_filter.mp ((Rhi.mem_sort (· ≤ ·)).mp (List.get_mem listR _))).2
        have hLi : e₀ (Lpts (sL i)) < mid := by
          dsimp [sL, mid]; split_ifs with hLm
          · exact hLm (Fin.mk_lt_mk.mpr (by omega))
          · exact (hLdir.resolve_left hLm) (Fin.mk_lt_mk.mpr (by omega))
        exact hLi.trans hRj
    obtain ⟨Ls, Rs, hLs, hRs, hLu, huR, hdirs, hLg, hRg, hLR⟩ := hsplit_LR
    have hLR_dom : ∀ i j, Ls i < Rs j := fun i j =>
      (hLu i).trans ((hu (show (0 : Fin 4) < 3 by decide)).trans (huR j))
    have hreal0 : ∀ (xs : Fin n → ℚ) (π : Equiv.Perm (Fin n)), StrictMono xs →
        (∀ i j, e₀ (xs i) < e₀ (xs j) ↔ π i < π j) → π ∈ H :=
      fun xs π hxs hord => ⟨e₀, he₀, xs, hxs, hord⟩
    have hreal_neg_of_anti : StrictAnti (e₀ ∘ Ls) →
        ∀ (xs : Fin n → ℚ) (π : Equiv.Perm (Fin n)), StrictMono xs →
          (∀ i j, -e₀ (xs i) < -e₀ (xs j) ↔ π i < π j) → π ∈ H := by
      intro hLa xs π hxs hord
      have hrev_in : revPerm n ∈ H := by
        refine hreal0 Ls (revPerm n) hLs fun i j => ?_
        change e₀ (Ls i) < e₀ (Ls j) ↔ n - 1 - i.val < n - 1 - j.val
        rcases lt_trichotomy i j with h | rfl | h
        · exact iff_of_false (hLa h).not_gt (by omega)
        · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        · exact iff_of_true (hLa h) (by omega)
      have hrp : revPerm n * π ∈ H := by
        refine hreal0 xs (revPerm n * π) hxs fun i j => ?_
        have h1' : e₀ (xs i) < e₀ (xs j) ↔ -e₀ (xs j) < -e₀ (xs i) := neg_lt_neg_iff.symm
        rw [h1', hord j i]
        change (π j).val < (π i).val ↔ n - 1 - (π i).val < n - 1 - (π j).val
        have hi2 := (π i).isLt; have hj2 := (π j).isLt; omega
      have heq : revPerm n * (revPerm n * π) = π := by
        rw [← mul_assoc, revPerm_mul_self, one_mul]
      exact heq ▸ hmul _ hrev_in _ hrp
    have hnsep_neg : ¬(![-e₀ (u 0), -e₀ (u 2), -e₀ (u 1), -e₀ (u 3)] ∈ relSep) := by
      intro h; apply hnsep
      rw [mem_relSep_iff] at h ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, neg_lt_neg_iff] at h ⊢
      rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
          ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, b, a⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, b, a⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, b, a⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, b, a⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, b, a⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨c, b, a⟩))
      · exact Or.inr (Or.inl ⟨c, b, a⟩)
      · exact Or.inl ⟨c, b, a⟩
    rcases hdirs with ⟨hLm, hRm⟩ | ⟨hLm, hRa⟩ | ⟨hLa, hRm⟩ | ⟨hLa, hRa⟩
    · exact perm_gen_inc_inc hn H h1 hmul hinv hu hLs hRs hLu huR (hinj_all e₀ he₀) hreal0
        hnsep hLm hRm hLg hRg
    · exact perm_gen_inc_dec hn H h1 hmul hinv hLs hRs hLR_dom hreal0 hLm hRa hLR
    · exact perm_gen_inc_dec hn H h1 hmul hinv hLs hRs hLR_dom (e := fun x => -e₀ x)
        (hreal_neg_of_anti hLa)
        (fun a b hab => neg_lt_neg (hLa hab))
        (fun a b hab => neg_lt_neg (hRm hab))
        (hLR.symm.imp (fun h i j => neg_lt_neg (h i j)) (fun h i j => neg_lt_neg (h i j)))
    · exact perm_gen_inc_inc hn H h1 hmul hinv hu hLs hRs hLu huR (e := fun x => -e₀ x)
        (neg_injective.comp (hinj_all e₀ he₀)) (hreal_neg_of_anti hLa) hnsep_neg
        (fun a b hab => neg_lt_neg (hLa hab))
        (fun a b hab => neg_lt_neg (hRa hab))
        (fun j => (hLg j).symm.imp (fun h i => neg_lt_neg (h i)) (fun h i => neg_lt_neg (h i)))
        (fun j => (hRg j).symm.imp (fun h i => neg_lt_neg (h i)) (fun h i => neg_lt_neg (h i)))
  intro n π
  by_cases hn : 4 ≤ n
  · exact hge4 n hn π
  · let π4 : Equiv.Perm (Fin 4) :=
      { toFun := fun i => if h : i.val < n then ⟨(π ⟨i.val, h⟩).val, by omega⟩ else i
        invFun := fun i => if h : i.val < n then ⟨(π.symm ⟨i.val, h⟩).val, by omega⟩ else i
        left_inv := fun i => by
          ext; dsimp only
          by_cases h1 : i.val < n
          · simp only [h1, ↓reduceDIte, (π ⟨i.val, h1⟩).isLt]; simp
          · simp only [h1, ↓reduceDIte]
        right_inv := fun i => by
          ext; dsimp only
          by_cases h1 : i.val < n
          · simp only [h1, ↓reduceDIte, (π.symm ⟨i.val, h1⟩).isLt]; simp
          · simp only [h1, ↓reduceDIte] }
    obtain ⟨f, hf, xs, hxs, hord⟩ := hge4 4 le_rfl π4
    refine ⟨f, hf, fun i => xs ⟨i.val, by omega⟩, fun a b hab => hxs (Fin.mk_lt_mk.mpr hab),
      fun i j => ?_⟩
    have h := hord ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have hpi : π4 ⟨i.val, by omega⟩ = ⟨(π i).val, by omega⟩ := by
      ext; dsimp [π4]; simp [i.isLt]
    have hpj : π4 ⟨j.val, by omega⟩ = ⟨(π j).val, by omega⟩ := by
      ext; dsimp [π4]; simp [j.isLt]
    rw [hpi, hpj] at h
    exact h

/-- If a temporal structure `(L, ℚ)` has only injective endomorphisms and admits an endomorphism
violating `relSep`, then `(L, ℚ)` is preserved by all permutations of `ℚ`. -/
theorem isPreservedByAllPermutations_of_not_relSep (L : Language.{u, v}) [L.IsRelational]
    [L.Structure ℚ] [htemp : IsTemporalStructure L]
    (hinj_all : ∀ e : ℚ → ℚ, IsStructurePolymorphism L (fun a : Fin 1 → ℚ => e (a 0)) →
      Function.Injective e)
    {e₀ : ℚ → ℚ} (he₀ : IsStructurePolymorphism L (fun a : Fin 1 → ℚ => e₀ (a 0)))
    {u : Fin 4 → ℚ} (hu : StrictMono u)
    (hnsep : ¬(![e₀ (u 0), e₀ (u 2), e₀ (u 1), e₀ (u 3)] ∈ relSep)) :
    IsPreservedByAllPermutations L ℚ := by
  classical
  have hend_perm : ∀ σ : ℚ ≃ ℚ, IsEndP L σ := by
    intro σ
    rw [isEndP_iff]
    intro k r x hx
    let S : Finset ℚ := Finset.univ.image x
    let T : Finset ℚ := S.image σ
    let n : ℕ := S.card
    have hTn : T.card = n := Finset.card_image_of_injective S σ.injective
    let listS : List ℚ := S.sort (· ≤ ·)
    let listT : List ℚ := T.sort (· ≤ ·)
    have hlenS : listS.length = n := Finset.length_sort _
    have hlenT : listT.length = n := by rw [Finset.length_sort]; exact hTn
    let src : Fin n → ℚ := fun i => listS.get ⟨i.val, by have := i.isLt; omega⟩
    let dst : Fin n → ℚ := fun i => listT.get ⟨i.val, by have := i.isLt; omega⟩
    have hsrc : StrictMono src := fun a b hab =>
      lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (S.pairwise_sort (· ≤ ·)) hab)
        ((List.nodup_iff_injective_get.mp (S.sort_nodup (· ≤ ·))).ne
          (fun h => hab.ne (Fin.ext (Fin.mk.inj h))))
    have hdst : StrictMono dst := fun a b hab =>
      lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (T.pairwise_sort (· ≤ ·)) hab)
        ((List.nodup_iff_injective_get.mp (T.sort_nodup (· ≤ ·))).ne
          (fun h => hab.ne (Fin.ext (Fin.mk.inj h))))
    have hmem_dst : ∀ i : Fin n, ∃ j : Fin n, dst j = σ (src i) := fun i => by
      have hiS : src i ∈ S := (S.mem_sort (· ≤ ·)).mp (List.get_mem listS _)
      have hiT : σ (src i) ∈ listT := (T.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem σ hiS)
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hiT
      exact ⟨⟨j.val, by have := j.isLt; omega⟩, hj⟩
    choose toF htoF using hmem_dst
    have htoF_inj : Function.Injective toF := fun a b hab =>
      hsrc.injective (σ.injective ((htoF a).symm.trans ((congrArg dst hab).trans (htoF b))))
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
    obtain ⟨f, hf, xs, hxs, hord⟩ := realizes_all_perms_of_not_relSep hinj_all he₀ hu hnsep n π
    obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating src xs hsrc hxs
    have hfa : Structure.RelMap r ((f ∘ α) ∘ x) :=
      (isEndP_iff L (f ∘ α)).mp (isEndP_comp hf (isEndP_orderIso L α)) r x hx
    have hprof : SameOrderProfile ((f ∘ α) ∘ x) (σ ∘ x) := by
      have hidx : ∀ a : Fin k, ∃ i : Fin n, src i = x a := fun a => by
        have hm : x a ∈ listS := (S.mem_sort (· ≤ ·)).mpr
          (Finset.mem_image_of_mem x (Finset.mem_univ a))
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
        exact ⟨⟨i.val, by have := i.isLt; omega⟩, hi⟩
      intro a b
      obtain ⟨i, hi⟩ := hidx a
      obtain ⟨j, hj⟩ := hidx b
      simp only [Function.comp_apply, ← hi, ← hj, hα i, hα j, ← htoF i, ← htoF j]
      rw [← not_lt, ← not_lt, hord j i]
      exact not_congr (hdst.lt_iff_lt (a := toF j) (b := toF i)).symm
    exact ((isTemporalRelation_iff_orderInvariant _).mp (htemp.definable_rel r)) hprof hfa
  intro σ
  refine ⟨⟨σ, fun f => isEmptyElim f, fun r x => ⟨fun h => ?_, fun h => ?_⟩⟩, fun _ => rfl⟩
  · have h' := (isEndP_iff L σ.symm).mp (hend_perm σ.symm) r (σ ∘ x) h
    convert h' using 1; ext i; exact (σ.symm_apply_apply (x i)).symm
  · exact (isEndP_iff L σ).mp (hend_perm σ) r x h

end PaperLib.Temporal
