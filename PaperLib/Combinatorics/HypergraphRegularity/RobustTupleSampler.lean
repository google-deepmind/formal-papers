module
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
open Finset Fintype
namespace Digraph
section TupleSampler
private lemma l1 {V : Type*} [Fintype V] [DecidableEq V]
  {M r : ℕ} {i j : Fin M} (h4 : i ≠ j) (a b : Fin r) :
  Fintype.card V * #(univ.filter fun ω : Fin M → Fin r → V ↦ ω i a = ω j b) =
   Fintype.card (Fin M → Fin r → V) := by
 let S : Finset (Fin M → Fin r → V) := univ.filter fun ω ↦ ω i a = ω j b
 change Fintype.card V * #S = Fintype.card (Fin M → Fin r → V)
 rw [← card_univ (α := V), ← card_univ (α := Fin M → Fin r → V), mul_comm, ← card_product]
 refine card_bij (fun p _ ↦ Function.update p.1 j (Function.update (p.1 j) b p.2))
  (fun _ _ ↦ mem_univ _) ?_ ?_
 ·rintro ⟨ω₁, v₁⟩ h₁ ⟨ω₂, v₂⟩ h₂ heq
  have h2 : ω₁ i a = ω₁ j b := (mem_filter.mp (mem_product.mp h₁).1).2
  have h3 : ω₂ i a = ω₂ j b := (mem_filter.mp (mem_product.mp h₂).1).2
  have hv : v₁ = v₂ := by
   have h5 := congrFun (congrFun heq j) b
   simpa using h5
  have hω : ω₁ = ω₂ := by
   funext k c
   by_cases hkj : k = j
   ·subst hkj
    by_cases hcb : c = b
    ·subst hcb
     have h1 := congrFun (congrFun heq i) a
     simp only [Function.update_of_ne h4] at h1
     rw [← h2, ← h3, h1]
    ·have hkc := congrFun (congrFun heq k) c
     simpa [Function.update_of_ne hcb] using hkc
   ·have hkc := congrFun (congrFun heq k) c
    simpa [Function.update_of_ne hkj] using hkc
  exact Prod.ext hω hv
 ·intro ω' _
  let ω : Fin M → Fin r → V := Function.update ω' j (Function.update (ω' j) b (ω' i a))
  have h6 : ω ∈ S := by
   refine mem_filter.mpr ⟨mem_univ _, ?_⟩
   simp [ω, Function.update_of_ne h4]
  refine ⟨(ω, ω' j b), mem_product.mpr ⟨h6, mem_univ _⟩, ?_⟩
  funext k c
  by_cases hkj : k = j
  ·subst hkj
   by_cases hcb : c = b
   ·subst hcb; simp [ω]
   ·simp [ω]
  ·simp [ω, Function.update_of_ne hkj]

private lemma l2 {T : Type*} [Fintype T]
  {M : ℕ} (Z : T → ℝ) (h4 : ∑ g : T, Z g = 0)
  (f : Fin 6 → Fin M) (t₀ : Fin 6) (h5 : ∀ t : Fin 6, f t = f t₀ → t = t₀) :
  ∑ ω : Fin M → T, ∏ t : Fin 6, Z (ω (f t)) = 0 := by
 classical
 by_cases hT : Nonempty T
 ·obtain ⟨g₀⟩ := hT
  let i₀ : Fin M := f t₀
  let Rest := {ω : Fin M → T // ω i₀ = g₀}
  let e : (Fin M → T) ≃ T × Rest :=
   {toFun := fun ω ↦ (ω i₀, ⟨Function.update ω i₀ g₀, by simp⟩)
    invFun := fun p ↦ Function.update p.2.val i₀ p.1
    left_inv := fun ω ↦ by
     funext i
     by_cases hi : i = i₀
     ·subst hi; simp
     ·simp [Function.update_of_ne hi]
    right_inv := fun ⟨g, ⟨ω₀, hω₀⟩⟩ ↦ by
     refine Prod.ext (by simp) (Subtype.ext ?_)
     funext i
     by_cases hi : i = i₀
     ·subst hi; simp [hω₀]
     ·simp [Function.update_of_ne hi] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h2 : ∀ (g : T) (ω₀ : Rest), (∏ t : Fin 6, Z (e.symm (g, ω₀) (f t))) =
     Z g * ∏ t ∈ univ.erase t₀, Z (ω₀.val (f t)) := by
   intro g ω₀
   rw [← mul_prod_erase univ (fun t ↦ Z (e.symm (g, ω₀) (f t))) (mem_univ t₀)]
   congr 1
   ·simp [e, i₀]
   ·refine prod_congr rfl fun t ht ↦ ?_
    have h3 : f t ≠ i₀ := fun h ↦ (mem_erase.mp ht).1 (h5 t h)
    simp [e, Function.update_of_ne h3]
  simp_rw [h2, ← mul_sum, ← sum_mul, h4, zero_mul]
 ·have h1 : IsEmpty T := not_nonempty_iff.mp hT
  have : IsEmpty (Fin M → T) := ⟨fun g ↦ h1.false (g (f t₀))⟩
  simp

private lemma l3 {M : ℕ} (hM : 0 < M) :
  #(univ.filter fun f : Fin 6 → Fin M ↦ #(univ.image f) ≤ 3) ≤ 729 * M ^ 3 := by
 let S := univ.filter fun f : Fin 6 → Fin M ↦ #(univ.image f) ≤ 3
 let T := (univ ×ˢ (univ ×ˢ univ) : Finset (Fin M × (Fin M × Fin M))) ×ˢ
  (univ : Finset (Fin 6 → Fin 3))
 let Φ : (Fin M × (Fin M × Fin M)) × (Fin 6 → Fin 3) → (Fin 6 → Fin M) := fun p t ↦ match p.2 t with
   | ⟨0, _⟩ => p.1.1
   | ⟨1, _⟩ => p.1.2.1
   | ⟨2, _⟩ => p.1.2.2
 have hb : S ⊆ T.image Φ := by
  intro f hf
  have h6 : #(univ.image f) ≤ 3 := (mem_filter.mp hf).2
  let i0 : Fin M := ⟨0, hM⟩
  have h7 : ∃ a b c : Fin M, ∀ t : Fin 6, f t = a ∨ f t = b ∨ f t = c := by
   let L := (univ.image f).toList
   have h9 : L.length ≤ 3 := by simpa [L] using h6
   refine ⟨L.getD 0 i0, L.getD 1 i0, L.getD 2 i0, fun t ↦ ?_⟩
   have ha : f t ∈ L := mem_toList.mpr (mem_image_of_mem f (mem_univ t))
   obtain ⟨v1, h4, h8⟩ := List.getElem_of_mem ha
   have hc : v1 < 3 := lt_of_lt_of_le h4 h9
   have h3 : L.getD v1 i0 = f t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]; simpa using h8
   interval_cases v1
   ·exact Or.inl h3.symm
   ·exact Or.inr (Or.inl h3.symm)
   ·exact Or.inr (Or.inr h3.symm)
  obtain ⟨a, b, c, h5⟩ := h7
  let v2 : Fin 6 → Fin 3 := fun t ↦
   if f t = a then ⟨0, by omega⟩ else if f t = b then ⟨1, by omega⟩ else ⟨2, by omega⟩
  refine mem_image.mpr ⟨((a, (b, c)), v2), by simp [T], ?_⟩
  funext t
  dsimp [Φ, v2]
  split_ifs with h1 h2
  ·exact h1.symm
  ·exact h2.symm
  ·rcases h5 t with h | h | h
   ·exact (h1 h).elim
   ·exact (h2 h).elim
   ·exact h.symm
 calc #S ≤ #(T.image Φ) := card_le_card hb
  _ ≤ #T := card_image_le
  _ = 729 * M ^ 3 := by
    simp only [T, card_product, card_univ, Fintype.card_fin, Fintype.card_fun]
    ring

private lemma l4 {T : Type*} [Fintype T] [DecidableEq T]
  {M : ℕ} (hM : 0 < M) (A : Finset T) (hT : 0 < Fintype.card T) :
  let p : ℝ := (#A : ℝ) / (Fintype.card T : ℝ)
  ∑ ω : Fin M → T, (∑ i : Fin M, ((if ω i ∈ A then (1 : ℝ) else 0) - p)) ^ 6 ≤
   729 * (M : ℝ) ^ 3 * (Fintype.card (Fin M → T) : ℝ) := by
 intro p
 let Z : T → ℝ := fun g ↦ (if g ∈ A then (1 : ℝ) else 0) - p
 have ho : 0 ≤ p := by positivity
 have hp : p ≤ 1 := by
  have hd : (#A : ℝ) ≤ (Fintype.card T : ℝ) := by exact_mod_cast card_le_univ A
  exact (div_le_one (Nat.cast_pos.mpr hT)).mpr hd
 have h3 : ∀ g : T, |Z g| ≤ 1 := fun g ↦ by
  dsimp [Z]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
 have h4 : ∑ g : T, Z g = 0 := by
  simp only [Z, sum_sub_distrib, Fintype.sum_ite_mem, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hl : (Fintype.card T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  dsimp [p]
  field_simp
  ring
 have h8 : ∀ ω : Fin M → T,
   (∑ i : Fin M, Z (ω i)) ^ 6 = ∑ f : Fin 6 → Fin M, ∏ t : Fin 6, Z (ω (f t)) := fun ω ↦ by
  rw [Fintype.sum_pow]
 change ∑ ω : Fin M → T, (∑ i : Fin M, Z (ω i)) ^ 6 ≤ _
 simp_rw [h8]
 rw [sum_comm]
 let GoodF : Finset (Fin 6 → Fin M) := univ.filter fun f ↦ #(univ.image f) ≤ 3
 have hk : ∀ f : Fin 6 → Fin M, f ∉ GoodF → ∑ ω : Fin M → T, ∏ t : Fin 6, Z (ω (f t)) = 0 := by
  intro f hf
  have hm : 3 < #(univ.image f) := by
   have hn : ¬ #(univ.image f) ≤ 3 := fun h ↦ hf (mem_filter.mpr ⟨mem_univ _, h⟩)
   omega
  have h7 : ∃ t₀ : Fin 6, ∀ t : Fin 6, f t = f t₀ → t = t₀ := by
   by_contra h1
   push Not at h1
   have hc : ∀ y ∈ univ.image f, 2 ≤ #(univ.filter fun t : Fin 6 ↦ f t = y) := by
    intro y hy
    obtain ⟨t₀, _, rfl⟩ := mem_image.mp hy
    obtain ⟨t₁, h9, hne⟩ := h1 t₀
    have he : ({t₀, t₁} : Finset (Fin 6)) ⊆ univ.filter fun t ↦ f t = f t₀ := by
     intro t ht
     rcases mem_insert.mp ht with rfl | ht1
     ·exact mem_filter.mpr ⟨mem_univ _, rfl⟩
     ·rw [mem_singleton.mp ht1]; exact mem_filter.mpr ⟨mem_univ _, h9⟩
    have h2 : #({t₀, t₁} : Finset (Fin 6)) = 2 := card_pair (Ne.symm hne)
    exact h2 ▸ card_le_card he
   have hg : ∑ y ∈ univ.image f, #(univ.filter fun t : Fin 6 ↦ f t = y) = 6 := by
    rw [← card_biUnion]
    ·have hi : (univ.image f).biUnion
       (fun y ↦ univ.filter fun t : Fin 6 ↦ f t = y) = univ := by
      ext t; simp
     rw [hi, card_univ, Fintype.card_fin]
    ·intro y₁ _ y₂ _ hne
     dsimp [Function.onFun]
     rw [disjoint_left]
     intro t ht1 ht2
     exact hne ((mem_filter.mp ht1).2.symm.trans (mem_filter.mp ht2).2)
   have hq : 2 * #(univ.image f) ≤ 6 := by
    calc 2 * #(univ.image f)
      = ∑ _y ∈ univ.image f, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
     _ ≤ ∑ y ∈ univ.image f, #(univ.filter fun t : Fin 6 ↦ f t = y) := sum_le_sum hc
     _ = 6 := hg
   omega
  obtain ⟨t₀, hj⟩ := h7
  exact l2 Z h4 f t₀ hj
 rw [← sum_subset (subset_univ GoodF) (fun f _ hf ↦ hk f hf)]
 have hh : ∀ f ∈ GoodF,
   (∑ ω : Fin M → T, ∏ t : Fin 6, Z (ω (f t))) ≤ (Fintype.card (Fin M → T) : ℝ) := by
  intro f _
  calc ∑ ω : Fin M → T, ∏ t : Fin 6, Z (ω (f t))
    ≤ ∑ _ω : Fin M → T, (1 : ℝ) := by
        refine sum_le_sum fun ω _ ↦ ?_
        have h5 : |∏ t : Fin 6, Z (ω (f t))| ≤ 1 :=
         Finset.prod_induction (fun t ↦ Z (ω (f t))) (fun x : ℝ ↦ |x| ≤ 1)
          (fun a b ha hb ↦ by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b])
          (by simp) (fun t _ ↦ h3 _)
        exact (le_abs_self _).trans h5
   _ = (Fintype.card (Fin M → T) : ℝ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
 calc ∑ f ∈ GoodF, ∑ ω : Fin M → T, ∏ t : Fin 6, Z (ω (f t))
   ≤ ∑ _f ∈ GoodF, (Fintype.card (Fin M → T) : ℝ) := sum_le_sum hh
  _ = (#GoodF : ℝ) * (Fintype.card (Fin M → T) : ℝ) := by rw [sum_const, nsmul_eq_mul]
  _ ≤ (729 * (M : ℝ) ^ 3) * (Fintype.card (Fin M → T) : ℝ) := by
    have h6 : (#GoodF : ℝ) ≤ 729 * (M : ℝ) ^ 3 := by
     exact_mod_cast l3 hM
    exact mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg _)

theorem exists_disjoint_tuple_family {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] {r : ℕ} (hr : 1 ≤ r) {c α : ℝ}
  (hc0 : 0 < c) (hc1 : c ≤ 1) (hα0 : 0 < α) (hα_le : α ≤ c / (16 * (r : ℝ) ^ 2))
  (𝒢 : I → Finset (Fin r → V))
  (h𝒢_inj : ∀ ι : I, ∀ g ∈ 𝒢 ι, Function.Injective g)
  (h𝒢_card : ∀ ι : I, c * (Fintype.card V : ℝ) ^ r ≤ (#(𝒢 ι) : ℝ))
  (hI_card : (Fintype.card I : ℝ) ≤ (Fintype.card V : ℝ) ^ 2)
  (hn_α : 2 / α ≤ (Fintype.card V : ℝ))
  (hn_big : 1000000 / (c ^ 6 * α ^ 3) ≤ (Fintype.card V : ℝ)) :
  ∃ ℱ : Finset (Fin r → V), (#ℱ : ℝ) ≤ α * (Fintype.card V : ℝ) ∧ (∀ g ∈ ℱ, Function.Injective g) ∧
   (∀ g₁ ∈ ℱ, ∀ g₂ ∈ ℱ, g₁ ≠ g₂ → ∀ a b : Fin r, g₁ a ≠ g₂ b) ∧
   (∀ ι : I, (c * α / 8) * (Fintype.card V : ℝ) ≤ (#(ℱ ∩ 𝒢 ι) : ℝ)) := by
 classical
 set n := Fintype.card V
 have h17 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
 have h1a : α ≤ 1 / 16 := by
  have h1 : c / (16 * (r : ℝ) ^ 2) ≤ 1 / 16 := by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact hα_le.trans h1
 have h14 : (2 : ℝ) ≤ α * (n : ℝ) := by linarith [(div_le_iff₀ hα0).mp hn_α]
 have hd : (0 : ℝ) < (n : ℝ) := by nlinarith
 have hE : 0 < n := by exact_mod_cast hd
 let M : ℕ := Nat.floor (α * (n : ℝ))
 have ho : (M : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
 have ha : α * (n : ℝ) / 2 ≤ (M : ℝ) := by
  have hlt : α * (n : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith
 have hb : 0 < M := by
  have : (1 : ℝ) ≤ (M : ℝ) := by linarith
  exact_mod_cast (by linarith : (0 : ℝ) < (M : ℝ))
 have hZ : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hb
 let T := Fin r → V
 let Ω := Fin M → T
 have hc : Fintype.card T = n ^ r := by simp [T, n]
 have h5 : 0 < Fintype.card T := by rw [hc]; exact pow_pos hE r
 have hP : 0 < Fintype.card Ω := by
  have : Fintype.card Ω = (Fintype.card T) ^ M := by simp [Ω]
  rw [this]; exact pow_pos h5 M
 have hf : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hP
 let Pairs : Finset (Fin M × Fin M) := (univ ×ˢ univ).filter fun p ↦ p.1 < p.2
 have h10 : (2 * #Pairs : ℝ) ≤ (M : ℝ) ^ 2 := by
  have hy : Disjoint Pairs (Pairs.map ⟨Prod.swap, Prod.swap_injective⟩) := by
   rw [disjoint_left]
   intro p hp1 hp2
   obtain ⟨q, hq, hI⟩ := mem_map.mp hp2
   have h1 : p.1 < p.2 := (mem_filter.mp hp1).2
   have h2 : q.1 < q.2 := (mem_filter.mp hq).2
   rw [← hI] at h1
   exact lt_asymm h1 h2
  have hF : 2 * #Pairs ≤ M * M := by
   have h1 : #Pairs + #(Pairs.map ⟨Prod.swap, Prod.swap_injective⟩) =
     #(Pairs ∪ Pairs.map ⟨Prod.swap, Prod.swap_injective⟩) :=
    (card_union_of_disjoint hy).symm
   rw [card_map] at h1
   have h2 : #(Pairs ∪ Pairs.map ⟨Prod.swap, Prod.swap_injective⟩) ≤ Fintype.card (Fin M × Fin M) :=
    card_le_univ _
   rw [Fintype.card_prod, Fintype.card_fin] at h2
   omega
  simpa [sq] using (Nat.cast_le (α := ℝ).mpr hF)
 let v3 : Ω → ℕ := fun ω ↦ #(Pairs.filter fun p ↦ ∃ a b : Fin r, ω p.1 a = ω p.2 b)
 have ht : (∑ ω : Ω, (v3 ω : ℝ)) ≤ (c * α / 32) * (n : ℝ) * (Fintype.card Ω : ℝ) := by
  have hO : ∑ ω : Ω, v3 ω =
    ∑ p ∈ Pairs, #(univ.filter fun ω : Ω ↦ ∃ a b : Fin r, ω p.1 a = ω p.2 b) := by
   simp_rw [v3, card_filter]
   rw [sum_comm]
  have hG : ∀ p ∈ Pairs, (#(univ.filter fun ω : Ω ↦ ∃ a b : Fin r, ω p.1 a = ω p.2 b) : ℝ) ≤
     ((r : ℝ) ^ 2 / (n : ℝ)) * (Fintype.card Ω : ℝ) := by
   intro p hp
   have hH : p.1 ≠ p.2 := ne_of_lt (mem_filter.mp hp).2
   have hK : (univ.filter fun ω : Ω ↦ ∃ a b : Fin r, ω p.1 a = ω p.2 b) ⊆
     (univ ×ˢ univ : Finset (Fin r × Fin r)).biUnion fun ab ↦
      univ.filter fun ω : Ω ↦ ω p.1 ab.1 = ω p.2 ab.2 := fun ω hω ↦ by
    obtain ⟨a, b, hab⟩ := (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨(a, b), mem_univ _, mem_filter.mpr ⟨mem_univ _, hab⟩⟩
   have hB : (#(univ.filter fun ω : Ω ↦ ∃ a b : Fin r, ω p.1 a = ω p.2 b) : ℝ) ≤
     ∑ ab : Fin r × Fin r, (#(univ.filter fun ω : Ω ↦ ω p.1 ab.1 = ω p.2 ab.2) : ℝ) := by
    exact_mod_cast (card_le_card hK).trans card_biUnion_le
   have hz : ∀ ab : Fin r × Fin r, (#(univ.filter fun ω : Ω ↦ ω p.1 ab.1 = ω p.2 ab.2) : ℝ) =
      (Fintype.card Ω : ℝ) / (n : ℝ) := fun ab ↦ by
    have h12 : (n : ℝ) * (#(univ.filter fun ω : Ω ↦ ω p.1 ab.1 = ω p.2 ab.2) : ℝ) =
      (Fintype.card Ω : ℝ) := by
     exact_mod_cast l1 (V := V) hH ab.1 ab.2
    rw [eq_div_iff hd.ne']; linarith
   calc _ ≤ ∑ _ab : Fin r × Fin r, ((Fintype.card Ω : ℝ) / (n : ℝ)) :=
      hB.trans (sum_le_sum fun ab _ ↦ (hz ab).le)
    _ = ((r : ℝ) ^ 2 / (n : ℝ)) * (Fintype.card Ω : ℝ) := by
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
       Nat.cast_mul]; ring
  have hM : (∑ ω : Ω, (v3 ω : ℝ)) ≤
    (#Pairs : ℝ) * (((r : ℝ) ^ 2 / (n : ℝ)) * (Fintype.card Ω : ℝ)) := by
   rw [← Nat.cast_sum, hO, Nat.cast_sum]
   exact (sum_le_sum hG).trans_eq (by rw [sum_const, nsmul_eq_mul])
  have hv : (#Pairs : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by linarith
  have hY : (M : ℝ) ^ 2 ≤ (α * (n : ℝ)) ^ 2 := by nlinarith
  have hcoef : (α * (n : ℝ)) ^ 2 / 2 * ((r : ℝ) ^ 2 / (n : ℝ)) ≤ (c * α / 32) * (n : ℝ) := by
   have h1 : α * (r : ℝ) ^ 2 ≤ c / 16 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (r : ℝ) ^ 2)).mp hα_le]
   rw [show (α * (n : ℝ)) ^ 2 / 2 * ((r : ℝ) ^ 2 / (n : ℝ)) =
    (α * (r : ℝ) ^ 2) * (α * (n : ℝ) / 2) by field_simp]
   nlinarith
  calc ∑ ω : Ω, (v3 ω : ℝ)
    ≤ (#Pairs : ℝ) * (((r : ℝ) ^ 2 / (n : ℝ)) * (Fintype.card Ω : ℝ)) := hM
   _ ≤ ((α * (n : ℝ)) ^ 2 / 2) * (((r : ℝ) ^ 2 / (n : ℝ)) * (Fintype.card Ω : ℝ)) :=
     mul_le_mul_of_nonneg_right (hv.trans (by linarith)) (by positivity)
   _ = ((α * (n : ℝ)) ^ 2 / 2 * ((r : ℝ) ^ 2 / (n : ℝ))) * (Fintype.card Ω : ℝ) := by ring
   _ ≤ (c * α / 32) * (n : ℝ) * (Fintype.card Ω : ℝ) := mul_le_mul_of_nonneg_right hcoef hf.le
 let v1 : Finset Ω := univ.filter fun ω ↦ (c * α / 8) * (n : ℝ) < (v3 ω : ℝ)
 have hW : (#v1 : ℝ) ≤ (1 / 4) * (Fintype.card Ω : ℝ) := by
  have hmarkov : (#v1 : ℝ) * ((c * α / 8) * (n : ℝ)) ≤
    (c * α / 32) * (n : ℝ) * (Fintype.card Ω : ℝ) := by
   calc (#v1 : ℝ) * ((c * α / 8) * (n : ℝ))
     = ∑ _ω ∈ v1, ((c * α / 8) * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ v1, (v3 ω : ℝ) := sum_le_sum fun ω hω ↦ (mem_filter.mp hω).2.le
    _ ≤ ∑ ω : Ω, (v3 ω : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
    _ ≤ (c * α / 32) * (n : ℝ) * (Fintype.card Ω : ℝ) := ht
  have hpos : 0 < (c * α / 8) * (n : ℝ) := by positivity
  nlinarith
 let BadHit : I → Finset Ω := fun ι ↦
  univ.filter fun ω ↦ (#(univ.filter fun i : Fin M ↦ ω i ∈ 𝒢 ι) : ℝ) < (c / 2) * (M : ℝ)
 have hh : ∀ ι : I, (#(BadHit ι) : ℝ) ≤ (46656 / (c ^ 6 * (M : ℝ) ^ 3)) * (Fintype.card Ω : ℝ) := by
  intro ι
  set p : ℝ := (#(𝒢 ι) : ℝ) / (Fintype.card T : ℝ)
  have h15 : c ≤ p := by
   dsimp [p]; rw [le_div_iff₀ (Nat.cast_pos.mpr h5), hc, Nat.cast_pow]; exact h𝒢_card ι
  have h6 := l4 hb (𝒢 ι) h5
  have hC : ∀ ω ∈ BadHit ι, (c ^ 6 / 64) * (M : ℝ) ^ 6 ≤
    (∑ i : Fin M, ((if ω i ∈ 𝒢 ι then (1 : ℝ) else 0) - p)) ^ 6 := fun ω hω ↦ by
   have hlt : (#(univ.filter fun i : Fin M ↦ ω i ∈ 𝒢 ι) : ℝ) < (c / 2) * (M : ℝ) :=
    (mem_filter.mp hω).2
   have hN : (∑ i : Fin M, ((if ω i ∈ 𝒢 ι then (1 : ℝ) else 0) - p)) =
     (#(univ.filter fun i : Fin M ↦ ω i ∈ 𝒢 ι) : ℝ) - (M : ℝ) * p := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 1
    simp [sum_boole]
   rw [hN]
   have h16 := pow_le_pow_left₀ (by positivity)
    (show (c / 2) * (M : ℝ) ≤ -((#(univ.filter fun i : Fin M ↦ ω i ∈ 𝒢 ι) : ℝ) - (M : ℝ) * p)
     by nlinarith) 6
   linarith [show (-((#(univ.filter fun i : Fin M ↦ ω i ∈ 𝒢 ι) : ℝ) - (M : ℝ) * p)) ^ 6 =
    ((#(univ.filter fun i : Fin M ↦ ω i ∈ 𝒢 ι) : ℝ) - (M : ℝ) * p) ^ 6 by ring,
    show (c ^ 6 / 64) * (M : ℝ) ^ 6 = ((c / 2) * (M : ℝ)) ^ 6 by ring]
  have hmarkov : (#(BadHit ι) : ℝ) * ((c ^ 6 / 64) * (M : ℝ) ^ 6) ≤
    729 * (M : ℝ) ^ 3 * (Fintype.card Ω : ℝ) := by
   calc (#(BadHit ι) : ℝ) * ((c ^ 6 / 64) * (M : ℝ) ^ 6)
     = ∑ _ω ∈ BadHit ι, ((c ^ 6 / 64) * (M : ℝ) ^ 6) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ BadHit ι, (∑ i : Fin M, ((if ω i ∈ 𝒢 ι then (1 : ℝ) else 0) - p)) ^ 6 := sum_le_sum hC
    _ ≤ ∑ ω : Ω, (∑ i : Fin M, ((if ω i ∈ 𝒢 ι then (1 : ℝ) else 0) - p)) ^ 6 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Even.pow_nonneg ⟨3, rfl⟩ _
    _ ≤ 729 * (M : ℝ) ^ 3 * (Fintype.card Ω : ℝ) := h6
  have hT : (#(BadHit ι) : ℝ) * (c ^ 6 * (M : ℝ) ^ 3) ≤ 46656 * (Fintype.card Ω : ℝ) :=
   le_of_mul_le_mul_right (by
    have h18 : (#(BadHit ι) : ℝ) * ((c ^ 6 / 64) * (M : ℝ) ^ 6) * 64 =
      (#(BadHit ι) : ℝ) * (c ^ 6 * (M : ℝ) ^ 3) * (M : ℝ) ^ 3 := by ring
    nlinarith) (by positivity : (0 : ℝ) < (M : ℝ) ^ 3)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c ^ 6 * (M : ℝ) ^ 3)]
  linarith
 have hU : (#(univ.biUnion BadHit) : ℝ) ≤ (1 / 2) * (Fintype.card Ω : ℝ) := by
  have h1 : (#(univ.biUnion BadHit) : ℝ) ≤ ∑ ι : I, (#(BadHit ι) : ℝ) := by
   exact_mod_cast (card_biUnion_le : #(univ.biUnion BadHit) ≤ ∑ ι : I, #(BadHit ι))
  have h2 : ∑ ι : I, (#(BadHit ι) : ℝ) ≤
    ((Fintype.card I : ℝ) * (46656 / (c ^ 6 * (M : ℝ) ^ 3))) * (Fintype.card Ω : ℝ) := by
   calc ∑ ι : I, (#(BadHit ι) : ℝ)
     ≤ ∑ _ι : I, ((46656 / (c ^ 6 * (M : ℝ) ^ 3)) * (Fintype.card Ω : ℝ)) :=
      sum_le_sum fun ι _ ↦ hh ι
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have hcoef : (Fintype.card I : ℝ) * (46656 / (c ^ 6 * (M : ℝ) ^ 3)) ≤ 1 / 2 := by
   have hn : (α * (n : ℝ) / 2) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) ha 3
   have hw : 1000000 ≤ c ^ 6 * α ^ 3 * (n : ℝ) := by
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < c ^ 6 * α ^ 3)).mp hn_big]
   rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < c ^ 6 * (M : ℝ) ^ 3)]
   calc (Fintype.card I : ℝ) * 46656 ≤ (n : ℝ) ^ 2 * 46656 :=
      mul_le_mul_of_nonneg_right hI_card (by norm_num)
    _ ≤ 1000000 * (n : ℝ) ^ 2 / 16 := by linarith [sq_nonneg (n : ℝ)]
    _ ≤ (c ^ 6 * α ^ 3 * (n : ℝ)) * (n : ℝ) ^ 2 / 16 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) (by norm_num)
    _ = (1 / 2) * (c ^ 6 * (α * (n : ℝ) / 2) ^ 3) := by ring
    _ ≤ (1 / 2) * (c ^ 6 * (M : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity)) (by norm_num)
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hcoef hf.le)
 have hA : ∃ ω : Ω, ω ∉ v1 ∧ ω ∉ univ.biUnion BadHit := by
  have hlt : #(v1 ∪ univ.biUnion BadHit) < Fintype.card Ω := by
   have hu : (#(v1 ∪ univ.biUnion BadHit) : ℝ) ≤ (#v1 : ℝ) + (#(univ.biUnion BadHit) : ℝ) := by
    exact_mod_cast card_union_le v1 (univ.biUnion BadHit)
   have hR : (#(v1 ∪ univ.biUnion BadHit) : ℝ) < (Fintype.card Ω : ℝ) := by linarith
   exact_mod_cast hR
  have hpos : 0 < #(univ \ (v1 ∪ univ.biUnion BadHit)) := by
   rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp hpos
  have he := (mem_sdiff.mp hω).2
  exact ⟨ω, fun h ↦ he (mem_union_left _ h), fun h ↦ he (mem_union_right _ h)⟩
 obtain ⟨ω, hS, hQ⟩ := hA
 have hs : (v3 ω : ℝ) ≤ (c * α / 8) * (n : ℝ) := by
  by_contra h3; push Not at h3; exact hS (mem_filter.mpr ⟨mem_univ _, h3⟩)
 have hm : ∀ ι : I, (c / 2) * (M : ℝ) ≤ (#(univ.filter fun i : Fin M ↦ ω i ∈ 𝒢 ι) : ℝ) := by
  intro ι; by_contra hlt; push Not at hlt
  exact hQ (mem_biUnion.mpr ⟨ι, mem_univ _, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩)
 let GoodIdx : Finset (Fin M) :=
  univ.filter fun i ↦ (∃ ι : I, ω i ∈ 𝒢 ι) ∧ ∀ j : Fin M, j < i → ∀ a b : Fin r, ω j a ≠ ω i b
 have h9 : ∀ i ∈ GoodIdx, ∀ j ∈ GoodIdx, i ≠ j → ∀ a b : Fin r, ω i a ≠ ω j b := by
  intro i hi j hj hij a b
  rcases lt_or_gt_of_ne hij with hlt | h3
  ·exact (mem_filter.mp hj).2.2 i hlt a b
  ·exact ((mem_filter.mp hi).2.2 j h3 b a).symm
 have hl : Set.InjOn ω (GoodIdx : Set (Fin M)) := fun i hi j hj heq ↦ by
  by_contra hne; exact h9 i hi j hj hne ⟨0, hr⟩ ⟨0, hr⟩ (congrFun heq ⟨0, hr⟩)
 let ℱ : Finset (Fin r → V) := GoodIdx.image ω
 refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
 ·exact (Nat.cast_le.mpr (card_image_le.trans ((card_le_univ _).trans_eq
   (Fintype.card_fin M)))).trans ho
 ·intro g hg; obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
  obtain ⟨ι, hι⟩ := (mem_filter.mp hi).2.1; exact h𝒢_inj ι (ω i) hι
 ·intro g₁ hg₁ g₂ hg₂ hne a b
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hg₁; obtain ⟨j, hj, rfl⟩ := mem_image.mp hg₂
  exact h9 i hi j hj (fun h ↦ hne (congrArg ω h)) a b
 ·intro ι
  let v2 := univ.filter fun i : Fin M ↦ ω i ∈ 𝒢 ι
  let BadI := v2.filter fun i : Fin M ↦ ∃ j : Fin M, j < i ∧ ∃ a b : Fin r, ω j a = ω i b
  have hk : #BadI ≤ v3 ω := by
   have h7 : ∀ i ∈ BadI, ∃ j : Fin M, j < i ∧ ∃ a b : Fin r, ω j a = ω i b :=
    fun i hi ↦ (mem_filter.mp hi).2
   classical
   let v4 : Fin M → Fin M × Fin M := fun i ↦
    if h : i ∈ BadI then ((h7 i h).choose, i) else (i, i)
   refine card_le_card_of_injOn v4 (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
   ·have h8 : i ∈ BadI := mem_coe.mp hi
    simp only [mem_coe, v4, h8, ↓reduceDIte, mem_filter]
    exact ⟨mem_filter.mpr ⟨mem_univ _, (h7 i h8).choose_spec.1⟩, (h7 i h8).choose_spec.2⟩
   ·simp only [v4, mem_coe.mp hi₁, mem_coe.mp hi₂, ↓reduceDIte] at heq
    exact (Prod.mk.inj heq).2
  have hL : v2 \ BadI ⊆ GoodIdx.filter fun i ↦ ω i ∈ 𝒢 ι := by
   intro i hi; rcases mem_sdiff.mp hi with ⟨hiH, hiNB⟩
   have h4 : ω i ∈ 𝒢 ι := (mem_filter.mp hiH).2
   exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨ι, h4⟩,
    fun j hji a b hab ↦ hiNB (mem_filter.mpr ⟨hiH, j, hji, a, b, hab⟩)⟩, h4⟩
  have hD : (GoodIdx.filter fun i ↦ ω i ∈ 𝒢 ι).image ω ⊆ ℱ ∩ 𝒢 ι := by
   intro g hg; obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
   rcases mem_filter.mp hi with ⟨hiG, h4⟩; exact mem_inter.mpr ⟨mem_image_of_mem ω hiG, h4⟩
  have hx : #(v2 \ BadI) ≤ #(ℱ ∩ 𝒢 ι) := by
   have h1 : #(v2 \ BadI) ≤ #(GoodIdx.filter fun i ↦ ω i ∈ 𝒢 ι) := card_le_card hL
   have h2 : #(GoodIdx.filter fun i ↦ ω i ∈ 𝒢 ι) = #((GoodIdx.filter fun i ↦ ω i ∈ 𝒢 ι).image ω) :=
    (card_image_of_injOn (hl.mono (filter_subset _ _))).symm
   exact h1.trans (h2.le.trans (card_le_card hD))
  have hJ : #(v2 \ BadI) + #BadI = #v2 := by
   have := card_sdiff_add_card_inter v2 BadI
   rwa [inter_eq_right.mpr (filter_subset _ _)] at this
  have hX : (c / 2) * (M : ℝ) ≤ (#v2 : ℝ) := hm ι
  have hV : (#BadI : ℝ) ≤ (c * α / 8) * (n : ℝ) := (Nat.cast_le.mpr hk).trans hs
  have h19 : (#(v2 \ BadI) : ℝ) + (#BadI : ℝ) = (#v2 : ℝ) := by exact_mod_cast hJ
  have h13 : (#(v2 \ BadI) : ℝ) ≤ (#(ℱ ∩ 𝒢 ι) : ℝ) := Nat.cast_le.mpr hx
  have h11 : (c * α / 4) * (n : ℝ) ≤ (c / 2) * (M : ℝ) := by
   linarith [mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ c / 2)]
  linarith [show (c * α / 8) * (n : ℝ) = (c * α / 4) * (n : ℝ) - (c * α / 8) * (n : ℝ) by ring]
end TupleSampler
private lemma l5 {V : Type*} [DecidableEq V] (A B : Finset V) :
  (#A : ℝ) - (#B : ℝ) ≤ (#(A \ B) : ℝ) := by
 have h2 : (#(A \ B) : ℝ) + (#(A ∩ B) : ℝ) = (#A : ℝ) := by
  exact_mod_cast card_sdiff_add_card_inter A B
 have h1 : (#(A ∩ B) : ℝ) ≤ (#B : ℝ) := Nat.cast_le.mpr (card_le_card inter_subset_right)
 linarith

private lemma l6 {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
  (A B : Finset V) :
  ∑ u ∈ A, #(B.filter fun v ↦ D.Adj u v) = ∑ v ∈ B, #(A.filter fun u ↦ D.Adj u v) := by
 simp_rw [card_filter]; rw [sum_comm]
section ConverseAndConnect
variable {V : Type*} [Fintype V]
theorem robustOutExpander_reverse (D : Digraph V) [DecidableRel D.Adj]
  {η₀ τ ν : ℝ} (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτη : 64 * τ ≤ η₀) (hη1 : η₀ ≤ 1 / 2)
  (hexp : ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
   (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
   (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤
    (#(univ.filter fun v ↦ ν * (Fintype.card V : ℝ) ≤ #(S.filter fun u ↦ D.Adj u v)) : ℝ))
  (hdeg : ∀ v : V, η₀ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
   η₀ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ)) :
  ∀ T : Finset V, 2 * τ * (Fintype.card V : ℝ) ≤ (#T : ℝ) →
   (#T : ℝ) ≤ (1 - 2 * τ) * (Fintype.card V : ℝ) →
   (#T : ℝ) + (ν ^ 2 / 2) * (Fintype.card V : ℝ) ≤ (#(univ.filter fun u ↦
     (ν ^ 2 / 2) * (Fintype.card V : ℝ) ≤ (#(T.filter fun v ↦ D.Adj u v) : ℝ)) : ℝ) := by
 classical
 intro T hTlo hThi
 set n : ℝ := (Fintype.card V : ℝ)
 set ν' : ℝ := ν ^ 2 / 2
 have h9 : 0 < τ := lt_of_lt_of_le hν0 hντ
 have hz : 0 < ν' := by positivity
 have hm : τ ≤ 1 / 128 := by linarith
 have hD : ν ≤ 1 / 128 := hντ.trans hm
 have hl : ν' ≤ τ / 2 := by dsimp [ν']; nlinarith
 by_cases h7 : Fintype.card V = 0
 ·have he : #T = 0 := by
   have := card_le_univ T; omega
  simp [n, h7, he]
 ·have h5 : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h7)
  set v1 := univ.filter fun u : V ↦ ν' * n ≤ (#(T.filter fun v ↦ D.Adj u v) : ℝ)
  by_contra hg
  push Not at hg
  set S := univ \ v1
  have hp : (#S : ℝ) + (#v1 : ℝ) = n := by
   have hh : #S + #v1 = Fintype.card V := by
    have := card_sdiff_add_card_inter (univ : Finset V) v1
    simpa using this
   dsimp [n]
   exact_mod_cast hh
  have hs : ∑ u ∈ S, (#(T.filter fun v ↦ D.Adj u v) : ℝ) ≤ n * (ν' * n) := by
   have hc : (#S : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) #v1]
   calc ∑ u ∈ S, (#(T.filter fun v ↦ D.Adj u v) : ℝ)
     ≤ ∑ _u ∈ S, (ν' * n) := sum_le_sum fun u hu ↦ by
         have hx : ¬ ν' * n ≤ (#(T.filter fun v ↦ D.Adj u v) : ℝ) := fun h ↦
          (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
         linarith
    _ = (#S : ℝ) * (ν' * n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n * (ν' * n) := mul_le_mul_of_nonneg_right hc (by positivity)
  have hn : τ * n ≤ (#v1 : ℝ) := by
   by_contra h8
   push Not at h8
   have hr : (#T : ℝ) * (η₀ * n) ≤ ∑ u : V, (#(T.filter fun v ↦ D.Adj u v) : ℝ) := by
    have h1 : ∑ u : V, #(T.filter fun v ↦ D.Adj u v) = ∑ v ∈ T, D.inDegree v := by
     rw [l6]
     refine sum_congr rfl fun v _ ↦ (D.inDegree_eq_card_filter v).symm
    rw [← Nat.cast_sum, h1, Nat.cast_sum]
    calc (#T : ℝ) * (η₀ * n) = ∑ _v ∈ T, (η₀ * n) := by rw [sum_const, nsmul_eq_mul]
     _ ≤ ∑ v ∈ T, (D.inDegree v : ℝ) := sum_le_sum fun v _ ↦ (hdeg v).2
   have hq : ∑ u : V, (#(T.filter fun v ↦ D.Adj u v) : ℝ) ≤
     (#v1 : ℝ) * (#T : ℝ) + n * (ν' * n) := by
    have hj : ∑ u : V, (#(T.filter fun v ↦ D.Adj u v) : ℝ) =
      (∑ u ∈ v1, (#(T.filter fun v ↦ D.Adj u v) : ℝ)) +
      (∑ u ∈ S, (#(T.filter fun v ↦ D.Adj u v) : ℝ)) := by
     rw [← sum_union disjoint_sdiff_self_right]
     congr 1; ext u; simp [S]
    rw [hj]
    have h1 : ∑ u ∈ v1, (#(T.filter fun v ↦ D.Adj u v) : ℝ) ≤ (#v1 : ℝ) * (#T : ℝ) := by
     calc ∑ u ∈ v1, (#(T.filter fun v ↦ D.Adj u v) : ℝ)
       ≤ ∑ _u ∈ v1, (#T : ℝ) := sum_le_sum fun u _ ↦ Nat.cast_le.mpr (card_filter_le T _)
      _ = (#v1 : ℝ) * (#T : ℝ) := by rw [sum_const, nsmul_eq_mul]
    linarith
   have hA : ν' * n ^ 2 ≤ (τ / 4) * (#T : ℝ) * n := by
    have h1 : ν' ≤ (τ / 4) * (2 * τ) := by dsimp [ν']; nlinarith
    have h2 : ν' * n ^ 2 ≤ (τ / 4) * (2 * τ * n) * n := by nlinarith
    nlinarith
   have h6 : (0 : ℝ) < (#T : ℝ) := by linarith [mul_pos h9 h5]
   have h1 : (#v1 : ℝ) * (#T : ℝ) < τ * n * (#T : ℝ) := mul_lt_mul_of_pos_right h8 h6
   have h2 : n * (ν' * n) = ν' * n ^ 2 := by ring
   have h3 : (64 * τ) * (#T : ℝ) * n ≤ (#T : ℝ) * (η₀ * n) := by
    have := mul_le_mul_of_nonneg_right hτη (mul_pos h6 h5).le
    linarith
   have h4 : τ * n * (#T : ℝ) = τ * (#T : ℝ) * n := by ring
   have hy : 0 < τ * (#T : ℝ) * n := mul_pos (mul_pos h9 h6) h5
   linarith
  have hd : τ * n ≤ (#S : ℝ) := by
   have hB : ν' * n ≤ τ * n / 2 := by
    have := mul_le_mul_of_nonneg_right hl h5.le
    linarith
   linarith
  have hb : (#S : ℝ) ≤ (1 - τ) * n := by linarith
  have ho := hexp S hd hb
  set v2 := univ.filter fun v : V ↦ ν * n ≤ (#(S.filter fun u ↦ D.Adj u v) : ℝ)
  have ha : (ν - ν') * n < (#(v2 ∩ T) : ℝ) := by
   have hu := card_union_add_card_inter v2 T
   have hf : #(v2 ∪ T) ≤ Fintype.card V := card_le_univ _
   have hR : (#v2 : ℝ) + (#T : ℝ) - n ≤ (#(v2 ∩ T) : ℝ) := by
    have h1 : (#(v2 ∪ T) : ℝ) + (#(v2 ∩ T) : ℝ) = (#v2 : ℝ) + (#T : ℝ) := by
     exact_mod_cast hu
    have h2 : (#(v2 ∪ T) : ℝ) ≤ n := Nat.cast_le.mpr hf
    linarith
   linarith
  have ht : (#(v2 ∩ T) : ℝ) * (ν * n) ≤ ∑ u ∈ S, (#(T.filter fun v ↦ D.Adj u v) : ℝ) := by
   have hk : ∑ u ∈ S, #(T.filter fun v ↦ D.Adj u v) =
     ∑ v ∈ T, #(S.filter fun u ↦ D.Adj u v) := l6 D S T
   rw [← Nat.cast_sum, hk, Nat.cast_sum]
   calc (#(v2 ∩ T) : ℝ) * (ν * n)
     = ∑ _v ∈ v2 ∩ T, (ν * n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ v2 ∩ T, (#(S.filter fun u ↦ D.Adj u v) : ℝ) :=
      sum_le_sum fun v hv ↦ (mem_filter.mp (mem_inter.mp hv).1).2
    _ ≤ ∑ v ∈ T, (#(S.filter fun u ↦ D.Adj u v) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ Nat.cast_nonneg _
  have hw : (ν - ν') * ν * n ^ 2 < (#(v2 ∩ T) : ℝ) * (ν * n) := by
   have hi : 0 < ν * n := mul_pos hν0 h5
   have := mul_lt_mul_of_pos_right ha hi
   linarith
  have hC : ν' ≤ (ν - ν') * ν := by dsimp [ν']; nlinarith
  nlinarith [sq_pos_of_pos h5]

theorem exists_short_dirPath_avoiding (D : Digraph V) [DecidableRel D.Adj]
  {η₀ τ ν : ℝ} (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτη : 64 * τ ≤ η₀) (hη1 : η₀ ≤ 1 / 2)
  (hn_big : 8 / ν ≤ (Fintype.card V : ℝ))
  (hexp : ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
   (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
   (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤
    (#(univ.filter fun v ↦ ν * (Fintype.card V : ℝ) ≤ #(S.filter fun u ↦ D.Adj u v)) : ℝ))
  (hdeg : ∀ v : V, η₀ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
   η₀ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ))
  (F : Finset V) (hF : (#F : ℝ) ≤ (ν / 2) * (Fintype.card V : ℝ))
  {u v : V} (huv : u ≠ v) :
  ∃ p : List V, p.Nodup ∧ p.IsChain D.Adj ∧ 2 ≤ p.length ∧ p.length ≤ ⌊4 / ν⌋₊ + 4 ∧
   p.head? = some u ∧ p.getLast? = some v ∧
   ∀ w ∈ p, w ≠ u → w ≠ v → w ∉ F := by
 classical
 set n : ℝ := (Fintype.card V : ℝ)
 have h8 : (8 : ℝ) ≤ ν * n := by linarith [(div_le_iff₀ hν0).mp hn_big]
 have hc : 0 < n := by nlinarith
 have hI : 64 * (τ * n) ≤ η₀ * n := by
  have := mul_le_mul_of_nonneg_right hτη hc.le; linarith
 have hH : ν * n ≤ τ * n := mul_le_mul_of_nonneg_right hντ hc.le
 let v3 : Finset V := F ∪ {u, v}
 have hr : (#v3 : ℝ) ≤ 3 * (ν * n) / 4 := by
  have h1 : #v3 ≤ #F + 2 := (card_union_le F {u, v}).trans (Nat.add_le_add_left (card_le_two) #F)
  have hq : (#v3 : ℝ) ≤ (#F : ℝ) + 2 := by exact_mod_cast h1
  have hs : (#F : ℝ) ≤ ν * n / 2 := by linarith [show (ν / 2) * n = ν * n / 2 by ring]
  linarith
 let v1 : Finset V := univ \ v3
 have h6 : ∀ A : Finset V, (#A : ℝ) - (#v3 : ℝ) ≤ (#(A ∩ v1) : ℝ) := by
  intro A
  have h1 : A \ v3 = A ∩ v1 := by ext x; simp [v1]
  rw [← h1]
  exact l5 A v3
 let v4 : Finset V → Finset V := fun prev ↦ prev ∪ v1.filter fun w ↦ ∃ z ∈ prev, D.Adj z w
 let R : ℕ → Finset V := fun t ↦ v4^[t] (v1.filter fun w ↦ D.Adj u w)
 have h5 : ∀ t : ℕ, R (t + 1) = v4 (R t) := fun t ↦ Function.iterate_succ_apply' v4 t _
 have h7 : ∀ t : ℕ, R t ⊆ v1 := by
  intro t
  induction t with
  | zero => exact filter_subset _ _
  | succ t ih => rw [h5]; exact union_subset ih (filter_subset _ _)
 have h4 : ∀ t : ℕ, R t ⊆ R (t + 1) := fun t ↦ by rw [h5]; exact subset_union_left
 have hu : τ * n ≤ (#(R 0) : ℝ) := by
  have hh : R 0 = (univ.filter fun w ↦ D.Adj u w) ∩ v1 := by
   ext w; simp [R, v1, and_comm]
  rw [hh]
  have hA : η₀ * n ≤ (#(univ.filter fun w ↦ D.Adj u w) : ℝ) := by
   rw [← D.outDegree_eq_card_filter u]; exact (hdeg u).1
  have hG := h6 (univ.filter fun w ↦ D.Adj u w)
  linarith
 have hj : ∀ t : ℕ,
   (1 - τ) * n < (#(R t) : ℝ) ∨ (#(R 0) : ℝ) + (t : ℝ) * (ν * n / 4) ≤ (#(R t) : ℝ) := by
  intro t
  induction t with
  | zero => right; simp
  | succ t ih =>
   rcases ih with hbig | hgrow
   ·left
    exact hbig.trans_le (Nat.cast_le.mpr (card_le_card (h4 t)))
   ·by_cases h9 : (1 - τ) * n < (#(R t) : ℝ)
    ·left; exact h9.trans_le (Nat.cast_le.mpr (card_le_card (h4 t)))
    ·push Not at h9
     have hlo : τ * n ≤ (#(R t) : ℝ) := by
      have : (0 : ℝ) ≤ (t : ℝ) * (ν * n / 4) := by positivity
      linarith
     have hC := hexp (R t) hlo h9
     set RN := univ.filter fun w ↦ ν * n ≤ (#((R t).filter fun z ↦ D.Adj z w) : ℝ)
     have hi : RN ∩ v1 ⊆ R (t + 1) := by
      intro w hw
      rcases mem_inter.mp hw with ⟨hwRN, hwA⟩
      have hm : 0 < #((R t).filter fun z ↦ D.Adj z w) := by
       have h1 : ν * n ≤ (#((R t).filter fun z ↦ D.Adj z w) : ℝ) := (mem_filter.mp hwRN).2
       exact_mod_cast (by linarith : (0 : ℝ) < (#((R t).filter fun z ↦ D.Adj z w) : ℝ))
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hm
      rcases mem_filter.mp hz with ⟨hzR, hzw⟩
      rw [h5]; exact mem_union_right _ (mem_filter.mpr ⟨hwA, z, hzR, hzw⟩)
     have hE : (#(R t) : ℝ) + ν * n / 4 ≤ (#(R (t + 1)) : ℝ) := by
      have h1 := h6 RN
      have h2 : (#(RN ∩ v1) : ℝ) ≤ (#(R (t + 1)) : ℝ) := Nat.cast_le.mpr (card_le_card hi)
      linarith
     right
     push_cast
     linarith
 have he : ∀ {q : List V} {z w : V}, q.Nodup → q.IsChain D.Adj → 2 ≤ q.length →
   q.head? = some u → q.getLast? = some z → D.Adj z w → w ∉ q →
   (q ++ [w]).Nodup ∧ (q ++ [w]).IsChain D.Adj ∧ (q ++ [w]).head? = some u := by
  intro q z w hnod hch hlo hhd hlt hzw hwnq
  refine ⟨List.nodup_append.mpr ⟨hnod, List.nodup_singleton w,
    fun a ha b hb hab ↦ hwnq (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩, ?_, ?_⟩
  ·rw [List.isChain_append]
   refine ⟨hch, List.IsChain.singleton w, fun x hx y hy ↦ ?_⟩
   rw [hlt, Option.mem_some_iff] at hx
   rw [← hx, show y = w by simpa [eq_comm] using hy]; exact hzw
  ·cases q with
   | nil => simp at hlo
   | cons a l => simpa using hhd
 have hk : ∀ t : ℕ, ∀ w ∈ R t,
   ∃ q : List V, q.Nodup ∧ q.IsChain D.Adj ∧ 2 ≤ q.length ∧ q.length ≤ t + 2 ∧
    q.head? = some u ∧ q.getLast? = some w ∧ ∀ x ∈ q, x = u ∨ x ∈ R t := by
  intro t
  induction t with
  | zero =>
   intro w hw
   have hp : w ≠ u := fun h ↦ (mem_sdiff.mp (h7 0 hw)).2 (mem_union_right _ (by simp [h]))
   refine ⟨[u, w], by simp [Ne.symm hp], by simp [(mem_filter.mp hw).2], by simp, by simp,
    rfl, rfl, fun x hx ↦ ?_⟩
   rcases List.mem_cons.mp hx with rfl | hx1
   ·exact Or.inl rfl
   ·rw [List.mem_singleton.mp hx1]; exact Or.inr hw
  | succ t ih =>
   intro w hw
   by_cases hd : w ∈ R t
   ·obtain ⟨q, hnod, hch, hlo, hhi, hhd, hlt, hmem⟩ := ih w hd
    exact ⟨q, hnod, hch, hlo, by omega, hhd, hlt, fun x hx ↦ (hmem x hx).imp_right (fun h ↦ h4 t h)⟩
   ·have hf := hw; rw [h5] at hf
    rcases mem_filter.mp ((mem_union.mp hf).resolve_left hd) with ⟨hwA, z, hzR, hzw⟩
    obtain ⟨q, hnod, hch, hlo, hhi, hhd, hlt, hmem⟩ := ih z hzR
    have hwnq : w ∉ q := fun hwq ↦ (hmem w hwq).elim
     (fun h ↦ (mem_sdiff.mp hwA).2 (mem_union_right _ (by simp [h]))) hd
    obtain ⟨h1, h2, h3⟩ := he hnod hch hlo hhd hlt hzw hwnq
    refine ⟨q ++ [w], h1, h2, by simp; omega, by simp; omega, h3, by simp, fun x hx ↦ ?_⟩
    rcases List.mem_append.mp hx with hxq | hxw
    ·exact (hmem x hxq).imp_right (fun h ↦ h4 t h)
    ·rw [List.mem_singleton.mp hxw]; exact Or.inr hw
 let T : ℕ := ⌊4 / ν⌋₊ + 1
 have hv : (1 - τ) * n < (#(R T) : ℝ) := by
  rcases hj T with hbig | hgrow
  ·exact hbig
  ·exfalso
   have hl : 4 / ν < (T : ℝ) := by dsimp [T]; push_cast; exact Nat.lt_floor_add_one _
   have h1 : (4 : ℝ) < (T : ℝ) * ν := (div_lt_iff₀ hν0).mp hl
   have h2 := mul_lt_mul_of_pos_right h1 hc
   have hD : (#(R T) : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
   linarith [Nat.cast_nonneg (α := ℝ) #(R 0)]
 let v2 : Finset V := v1.filter fun w ↦ D.Adj w v
 have ht : τ * n ≤ (#v2 : ℝ) := by
  have hg : v2 = (univ.filter fun w ↦ D.Adj w v) ∩ v1 := by
   ext w; simp [v2, v1, and_comm]
  rw [hg]
  have hB : η₀ * n ≤ (#(univ.filter fun w ↦ D.Adj w v) : ℝ) := by
   rw [← D.inDegree_eq_card_filter v]; exact (hdeg v).2
  linarith [h6 (univ.filter fun w ↦ D.Adj w v)]
 have hn : 0 < #(R T ∩ v2) := by
  have h1 : (#(R T ∪ v2) : ℝ) + (#(R T ∩ v2) : ℝ) = (#(R T) : ℝ) + (#v2 : ℝ) := by
   exact_mod_cast card_union_add_card_inter (R T) v2
  have h2 : (#(R T ∪ v2) : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
  exact_mod_cast (by linarith : (0 : ℝ) < (#(R T ∩ v2) : ℝ))
 obtain ⟨w, hw⟩ := Finset.card_pos.mp hn
 rcases mem_inter.mp hw with ⟨hwRT, hwInV⟩
 obtain ⟨q, hnod, hch, hlo, hhi, hhd, hlt, hmem⟩ := hk T w hwRT
 have ho : v ∉ q := fun hvq ↦ (hmem v hvq).elim huv.symm
  (fun hvR ↦ (mem_sdiff.mp (h7 T hvR)).2 (mem_union_right _ (by simp)))
 obtain ⟨h1, h2, h3⟩ := he hnod hch hlo hhd hlt (mem_filter.mp hwInV).2 ho
 refine ⟨q ++ [v], h1, h2, by simp; omega, by simp; omega, h3, by simp, fun x hx hxu hxv ↦ ?_⟩
 rcases List.mem_append.mp hx with hxq | hxv'
 ·rcases hmem x hxq with rfl | hxR
  ·exact (hxu rfl).elim
  ·exact fun hxF ↦ (mem_sdiff.mp (h7 T hxR)).2 (mem_union_left _ hxF)
 ·exact (hxv (List.mem_singleton.mp hxv')).elim
end ConverseAndConnect
section GadgetDefs
/-- Alternating absorbing gadget for `x`. -/
def IsAbsGadget {V : Type*} (D : Digraph V) {k : ℕ} (hk : 1 ≤ k) (x : V)
  (g : Fin (2 * k) → V) : Prop :=
 Function.Injective g ∧
 (∀ a : Fin (2 * k), g a ≠ x) ∧
 (∀ i : Fin k, D.Adj (g ⟨2 * i.val, by omega⟩) (g ⟨2 * i.val + 1, by omega⟩)) ∧
 (∀ i : Fin (k - 1), D.Adj (g ⟨2 * i.val, by omega⟩) (g ⟨2 * (i.val + 1) + 1, by omega⟩)) ∧
 D.Adj (g ⟨2 * (k - 1), by omega⟩) x ∧
 D.Adj x (g ⟨1, by omega⟩)

theorem isAbsGadget_iff {V : Type*} (D : Digraph V) {k : ℕ} (hk : 1 ≤ k) (x : V)
  (g : Fin (2 * k) → V) :
  IsAbsGadget D hk x g ↔ Function.Injective g ∧ (∀ a : Fin (2 * k), g a ≠ x) ∧
   (∀ i : Fin k, D.Adj (g ⟨2 * i.val, by omega⟩) (g ⟨2 * i.val + 1, by omega⟩)) ∧
   (∀ i : Fin (k - 1), D.Adj (g ⟨2 * i.val, by omega⟩) (g ⟨2 * (i.val + 1) + 1, by omega⟩)) ∧
   D.Adj (g ⟨2 * (k - 1), by omega⟩) x ∧
   D.Adj x (g ⟨1, by omega⟩) :=
 Iff.rfl

/-- Reservoir `L`-path from `u` to `v` avoiding `B`. -/
def IsResPath {V : Type*} (D : Digraph V) (B : Finset V) {L : ℕ} (hL : 1 ≤ L) (u v : V)
  (g : Fin L → V) : Prop :=
 Function.Injective g ∧
 (∀ a : Fin L, g a ∉ B ∧ g a ≠ u ∧ g a ≠ v) ∧
 D.Adj u (g ⟨0, by omega⟩) ∧
 (∀ i : Fin (L - 1), D.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) ∧
 D.Adj (g ⟨L - 1, by omega⟩) v

theorem isResPath_iff {V : Type*} (D : Digraph V) (B : Finset V) {L : ℕ} (hL : 1 ≤ L) (u v : V)
  (g : Fin L → V) :
  IsResPath D B hL u v g ↔ Function.Injective g ∧ (∀ a : Fin L, g a ∉ B ∧ g a ≠ u ∧ g a ≠ v) ∧
   D.Adj u (g ⟨0, by omega⟩) ∧
   (∀ i : Fin (L - 1), D.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) ∧
   D.Adj (g ⟨L - 1, by omega⟩) v :=
 Iff.rfl
end GadgetDefs
private lemma l7 {V : Type*} {s : ℕ} {f : Fin s → V} {w : V}
  (h2 : Function.Injective f) (h1 : ∀ a : Fin s, f a ≠ w) :
  Function.Injective (Fin.snoc f w) := by
 intro a b
 refine Fin.lastCases ?_ (fun a' ↦ ?_) a
 ·refine Fin.lastCases (fun _ ↦ rfl) (fun b' hab ↦ ?_) b
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact (h1 b' hab.symm).elim
 ·refine Fin.lastCases (fun hab ↦ ?_) (fun b' hab ↦ ?_) b
  ·simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact (h1 a' hab).elim
  ·simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (h2 hab)
section GadgetCounting
variable {V : Type*} [Fintype V]
private lemma l8 (R : V → V → Prop) [DecidableRel R]
  {d c m : ℝ} (h7 : ∀ w : V, d ≤ (#(univ.filter fun z ↦ R z w) : ℝ))
  {A : Finset V} (hA : (1 - c) * (Fintype.card V : ℝ) < (#A : ℝ))
  (hm : m + c * (Fintype.card V : ℝ) ≤ d) :
  (univ.filter fun w ↦ m ≤ (#(A.filter fun z ↦ R z w) : ℝ)) = univ := by
 classical
 ext w; simp only [mem_filter, mem_univ, true_and, iff_true]
 have h6 : (#(univ \ A) : ℝ) < c * (Fintype.card V : ℝ) := by
  have h4 : #(univ \ A) + #A = Fintype.card V := by
   have := card_sdiff_add_card_inter (univ : Finset V) A; simpa using this
  have ha : (#(univ \ A) : ℝ) + (#A : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h4
  linarith
 have h5 : (univ.filter fun z ↦ R z w) \ (univ \ A) ⊆ A.filter fun z ↦ R z w := by
  intro z hz; rcases mem_sdiff.mp hz with ⟨h1, h2⟩
  exact mem_filter.mpr ⟨by by_contra h3; exact h2 (mem_sdiff.mpr ⟨mem_univ _, h3⟩),
   (mem_filter.mp h1).2⟩
 have h8 := l5 (univ.filter fun z ↦ R z w) (univ \ A)
 have h9 : (#((univ.filter fun z ↦ R z w) \ (univ \ A)) : ℝ) ≤
   (#(A.filter fun z ↦ R z w) : ℝ) := Nat.cast_le.mpr (card_le_card h5)
 linarith [h7 w]

private lemma l9 {m : ℕ}
  (P : ∀ s : ℕ, (Fin s → V) → Prop) [∀ s, DecidablePred (P s)]
  {M : ℝ} (hM : 0 ≤ M) (h0 : P 0 Fin.elim0)
  (h6 : ∀ s, s < m → ∀ f : Fin s → V, P s f →
   M ≤ (#(univ.filter fun v : V ↦ P (s + 1) (Fin.snoc f v)) : ℝ)) :
  M ^ m ≤ (#(univ.filter (P m)) : ℝ) := by
 classical
 induction m with
 | zero =>
   simp only [pow_zero]
   exact_mod_cast (Finset.card_pos.mpr ⟨Fin.elim0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩)
 | succ m ih =>
   have h5 := ih (fun s hs f hf ↦ h6 s (Nat.lt_succ_of_lt hs) f hf)
   let S := univ.filter (P m)
   let v1 := S.sigma fun f ↦ univ.filter fun v : V ↦ P (m + 1) (Fin.snoc f v)
   let φ : (Σ _ : Fin m → V, V) → (Fin (m + 1) → V) := fun q ↦ Fin.snoc q.1 q.2
   have h3 : Set.InjOn φ (v1 : Set _) := by
    rintro ⟨f₁, v₁⟩ _ ⟨f₂, v₂⟩ _ heq
    have hv : v₁ = v₂ := by simpa [φ] using congrFun heq (Fin.last m)
    have hf : f₁ = f₂ := by
     funext i; simpa [φ] using congrFun heq i.castSucc
    subst hf; subst hv; rfl
   have h4 : Set.MapsTo φ (v1 : Set _) ((univ.filter (P (m + 1))) : Set _) := by
    rintro ⟨f, v⟩ hq
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hq).2).2⟩
   have h2 : #v1 ≤ #(univ.filter (P (m + 1))) := card_le_card_of_injOn φ h4 h3
   have h1 : (#S : ℝ) * M ≤ (#v1 : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc (#S : ℝ) * M = ∑ _f ∈ S, M := by rw [sum_const, nsmul_eq_mul]
     _ ≤ ∑ f ∈ S, (#(univ.filter fun v : V ↦ P (m + 1) (Fin.snoc f v)) : ℝ) :=
       sum_le_sum fun f hf ↦ h6 m (Nat.lt_succ_self m) f (mem_filter.mp hf).2
   rw [pow_succ]
   calc M ^ m * M ≤ (#S : ℝ) * M := mul_le_mul_of_nonneg_right h5 hM
    _ ≤ (#v1 : ℝ) := h1
    _ ≤ (#(univ.filter (P (m + 1))) : ℝ) := Nat.cast_le.mpr h2

theorem card_absGadgets_ge (D : Digraph V) [DecidableRel D.Adj]
  {η₀ τ ν : ℝ} (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτη : 64 * τ ≤ η₀) (hη1 : η₀ ≤ 1 / 2)
  (hexp : ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
   (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
   (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤
    (#(univ.filter fun v ↦ ν * (Fintype.card V : ℝ) ≤ #(S.filter fun u ↦ D.Adj u v)) : ℝ))
  (hdeg : ∀ v : V, η₀ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
   η₀ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ))
  (k : ℕ) (hk_ge : Nat.ceil (1 / (ν ^ 2 / 2)) + 1 ≤ k)
  (hn_big : 4 * (2 * (k : ℝ)) / (ν ^ 2 / 2) ≤ (Fintype.card V : ℝ))
  (x : V) :
  ∃ S : Finset (Fin (2 * k) → V), (∀ g ∈ S, IsAbsGadget D (by omega : 1 ≤ k) x g) ∧
   ((ν ^ 2 / 2) / 2) ^ (2 * k) * (Fintype.card V : ℝ) ^ (2 * k) ≤ (#S : ℝ) := by
 classical
 set n : ℝ := (Fintype.card V : ℝ)
 set ν' : ℝ := ν ^ 2 / 2
 have hd : 1 ≤ k := by omega
 have hj : 0 < ν' := by positivity
 have hJ : τ ≤ 1 / 128 := by linarith
 have hW : ν ≤ 1 / 128 := hντ.trans hJ
 have hk : ν' ≤ ν := by dsimp [ν']; nlinarith
 have hK : 4 * (2 * (k : ℝ)) ≤ ν' * n := by linarith [(div_le_iff₀ hj).mp hn_big]
 have he : 0 < n := by
  have hQ : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith
 have hH : ν' * n ≤ ν * n := mul_le_mul_of_nonneg_right hk he.le
 have hG : ν' * n ≤ η₀ * n := mul_le_mul_of_nonneg_right (hk.trans (by linarith)) he.le
 have hz := robustOutExpander_reverse D hν0 hντ hτη hη1 hexp hdeg
 let v4 : Finset V → Finset V := fun A ↦
  univ.filter fun u ↦ ν' * n ≤ (#(A.filter fun v ↦ D.Adj u v) : ℝ)
 let v5 : Finset V → Finset V := fun A ↦
  univ.filter fun v ↦ ν * n ≤ (#(A.filter fun u ↦ D.Adj u v) : ℝ)
 let v6 : Finset V → Finset V := fun prev ↦ v5 (v4 prev)
 let v1 : ℕ → Finset V := fun j ↦ v6^[j] (univ.filter fun v ↦ D.Adj x v)
 let v2 : ℕ → Finset V := fun j ↦ v4 (v1 j)
 have h3 : ∀ j : ℕ, v1 (j + 1) = v5 (v2 j) := fun j ↦ Function.iterate_succ_apply' v6 j _
 have h8 : ∀ A : Finset V, (1 - 2 * τ) * n < (#A : ℝ) → v4 A = univ := fun A hA ↦
  l8 (fun v u ↦ D.Adj u v)
   (fun u ↦ by rw [← D.outDegree_eq_card_filter u]; exact (hdeg u).1) hA (by nlinarith)
 have h9 : ∀ A : Finset V, (1 - τ) * n < (#A : ℝ) → v5 A = univ := fun A hA ↦
  l8 (fun u v ↦ D.Adj u v)
   (fun v ↦ by rw [← D.inDegree_eq_card_filter v]; exact (hdeg v).2) hA (by nlinarith)
 have hN : η₀ * n ≤ (#(v1 0) : ℝ) := by
  change η₀ * n ≤ (#(univ.filter fun v ↦ D.Adj x v) : ℝ)
  rw [← D.outDegree_eq_card_filter x]; exact (hdeg x).1
 have hp : ∀ j : ℕ, v1 j = univ ∨ (#(v1 0) : ℝ) + (j : ℝ) * (ν' * n) ≤ (#(v1 j) : ℝ) := by
  intro j
  induction j with
  | zero => right; simp
  | succ j ih =>
   rcases ih with huniv | hgrow
   ·left; rw [h3]
    have hU : v2 j = univ := h8 _ (by rw [huniv, card_univ]; nlinarith)
    exact h9 _ (by rw [hU, card_univ]; nlinarith)
   ·by_cases h5 : (1 - 2 * τ) * n < (#(v1 j) : ℝ)
    ·left; rw [h3]
     have hU : v2 j = univ := h8 (v1 j) h5
     exact h9 _ (by rw [hU, card_univ]; nlinarith)
    ·push Not at h5
     have hv : 2 * τ * n ≤ (#(v1 j) : ℝ) := by nlinarith
     have hM : (#(v1 j) : ℝ) + ν' * n ≤ (#(v2 j) : ℝ) := hz (v1 j) hv h5
     by_cases h4 : (1 - τ) * n < (#(v2 j) : ℝ)
     ·left; rw [h3]; exact h9 (v2 j) h4
     ·push Not at h4
      have hu : τ * n ≤ (#(v2 j) : ℝ) := by linarith
      have hO : (#(v2 j) : ℝ) + ν * n ≤ (#(v1 (j + 1)) : ℝ) := by
       rw [h3]; exact hexp (v2 j) hu h4
      right; push_cast; linarith
 have ho : v2 (k - 1) = univ := by
  have hx : 1 / ν' ≤ ((k - 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hq : v1 (k - 1) = univ := by
   rcases hp (k - 1) with huniv | hgrow
   ·exact huniv
   ·exfalso
    have h1 : n ≤ ((k - 1 : ℕ) : ℝ) * (ν' * n) := by
     have := (div_le_iff₀ hj).mp hx; nlinarith
    have hT : (#(v1 (k - 1)) : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
    nlinarith
  exact h8 (v1 (k - 1)) (by rw [hq, card_univ]; nlinarith)
 let P : ∀ s : ℕ, (Fin s → V) → Prop := fun s h ↦ Function.Injective h ∧ (∀ a : Fin s, h a ≠ x) ∧
  (∀ a : Fin s, if a.val % 2 = 0 then h a ∈ v2 (k - 1 - a.val / 2)
   else h a ∈ v1 (k - 1 - a.val / 2)) ∧
  (∀ h0 : 0 < s, D.Adj (h ⟨0, h0⟩) x) ∧
  (∀ a : Fin s, ∀ ha : a.val + 1 < s,
   if a.val % 2 = 0 then D.Adj (h a) (h ⟨a.val + 1, ha⟩)
   else D.Adj (h ⟨a.val + 1, ha⟩) (h a))
 have hn : P 0 Fin.elim0 :=
  ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun h ↦ by omega,
   fun a ↦ Fin.elim0 a⟩
 have hB : ∀ s, s < 2 * k → ∀ f : Fin s → V, P s f →
   ν' * n / 2 ≤ (#(univ.filter fun v : V ↦ P (s + 1) (Fin.snoc f v)) : ℝ) := by
  intro s hs f ⟨hfinj, hfx, hfmem, hf0, hfadj⟩
  let v3 : Finset V := insert x (univ.image f)
  have hL : (#v3 : ℝ) ≤ (s : ℝ) + 1 := by
   have h1 : #v3 ≤ 1 + #(univ.image f) := by
    dsimp [v3]; have := card_insert_le x (univ.image f); omega
   have h2 : #(univ.image f) ≤ s := card_image_le.trans (by simp)
   exact_mod_cast (by omega : #v3 ≤ s + 1)
  have h7 : ∀ w : V, w ∉ v3 →
    (if s % 2 = 0 then w ∈ v2 (k - 1 - s / 2) else w ∈ v1 (k - 1 - s / 2)) →
    (s = 0 → D.Adj w x) →
    (∀ hsp : 0 < s,
     if (s - 1) % 2 = 0 then D.Adj (f ⟨s - 1, by omega⟩) w
     else D.Adj w (f ⟨s - 1, by omega⟩)) →
    P (s + 1) (Fin.snoc f w) := by
   intro w hwF hwMem hw0 hwAdj
   have hF : w ≠ x := fun h ↦ hwF (h ▸ mem_insert_self x _)
   have hE : ∀ a : Fin s, f a ≠ w := fun a h ↦
    hwF (mem_insert_of_mem (h ▸ mem_image_of_mem f (mem_univ a)))
   refine ⟨l7 hfinj hE, ?_, ?_, ?_, ?_⟩
   ·intro a; refine Fin.lastCases (by simpa using hF) (fun a' ↦ by simpa using hfx a') a
   ·intro a; refine Fin.lastCases (by simpa using hwMem) (fun a' ↦ by simpa using hfmem a') a
   ·intro _
    by_cases hs0 : s = 0
    ·subst hs0
     have h0 : (⟨0, by omega⟩ : Fin 1) = Fin.last 0 := rfl
     rw [h0, Fin.snoc_last]; exact hw0 rfl
    ·have hb : 0 < s := by omega
     have heq : (⟨0, by omega⟩ : Fin (s + 1)) = (⟨0, hb⟩ : Fin s).castSucc := rfl
     rw [heq, Fin.snoc_castSucc]; exact hf0 hb
   ·intro a ha
    by_cases hP : a.val + 1 = s
    ·have hsp : 0 < s := by omega
     have ha_eq : a = (⟨s - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by dsimp; omega)
     have ha1_eq : (⟨a.val + 1, ha⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by dsimp; omega)
     have hD : a.val = s - 1 := by omega
     rw [ha1_eq, Fin.snoc_last, ha_eq, Fin.snoc_castSucc]; simpa [hD] using hwAdj hsp
    ·have hc : a.val + 1 < s := by omega
     let a' : Fin s := ⟨a.val, by omega⟩
     have ha_eq : a = a'.castSucc := rfl
     have ha1_eq : (⟨a.val + 1, ha⟩ : Fin (s + 1)) = (⟨a.val + 1, hc⟩ : Fin s).castSucc := rfl
     have h1 : Fin.snoc (α := fun _ ↦ V) f w a = f a' := by
      rw [ha_eq, Fin.snoc_castSucc]
     rw [ha1_eq, Fin.snoc_castSucc, h1]
     exact hfadj a' hc
  have h6 : ∀ (Base : Finset V), ν' * n ≤ (#Base : ℝ) →
    (∀ w ∈ Base, w ∉ v3 → P (s + 1) (Fin.snoc f w)) →
    ν' * n / 2 ≤ (#(univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w)) : ℝ) := by
   intro Base hBase hok
   have hC : Base \ v3 ⊆ univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w) := fun w hw ↦
    mem_filter.mpr ⟨mem_univ _, hok w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2⟩
   have hR := l5 Base v3
   have hS : (#(Base \ v3) : ℝ) ≤ (#(univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w)) : ℝ) :=
    Nat.cast_le.mpr (card_le_card hC)
   have hV : (s : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : s + 1 ≤ 2 * k)
   linarith
  by_cases hs0 : s = 0
  ·subst hs0
   refine h6 (univ.filter fun w ↦ D.Adj w x)
    (hG.trans (by rw [← D.inDegree_eq_card_filter x]; exact (hdeg x).2))
    (fun w hw hwnF ↦ h7 w hwnF (by simp [ho])
     (fun _ ↦ (mem_filter.mp hw).2) (fun h ↦ by omega))
  ·have hsp : 0 < s := by omega
   by_cases hf : s % 2 = 0
   ·have hi : (s - 1) % 2 ≠ 0 := by omega
    have hprev_mem := hfmem ⟨s - 1, by omega⟩
    simp only [hi, ↓reduceIte] at hprev_mem
    rw [show k - 1 - (s - 1) / 2 = (k - 1 - s / 2) + 1 by omega, h3] at hprev_mem
    exact h6 ((v2 (k - 1 - s / 2)).filter fun w ↦ D.Adj w (f ⟨s - 1, by omega⟩))
     (hH.trans (mem_filter.mp hprev_mem).2)
     (fun w hw hwnF ↦ h7 w hwnF (by simp [hf, (mem_filter.mp hw).1])
      (fun h ↦ (hs0 h).elim) (fun _ ↦ by simp [hi, (mem_filter.mp hw).2]))
   ·have hg : (s - 1) % 2 = 0 := by omega
    have hprev_mem := hfmem ⟨s - 1, by omega⟩
    simp only [hg, ↓reduceIte] at hprev_mem
    rw [show (s - 1) / 2 = s / 2 by omega] at hprev_mem
    exact h6 ((v1 (k - 1 - s / 2)).filter fun w ↦ D.Adj (f ⟨s - 1, by omega⟩) w)
     (mem_filter.mp hprev_mem).2
     (fun w hw hwnF ↦ h7 w hwnF (by simp [hf, (mem_filter.mp hw).1])
      (fun h ↦ (hs0 h).elim) (fun _ ↦ by simp [hg, (mem_filter.mp hw).2]))
 have hr := l9 P (M := ν' * n / 2) (by positivity) hn hB
 let σ : Fin (2 * k) → Fin (2 * k) := fun a ↦ ⟨2 * (k - 1 - a.val / 2) + a.val % 2, by omega⟩
 have hl : ∀ a : Fin (2 * k), σ (σ a) = a := fun a ↦ Fin.ext (by dsimp [σ]; omega)
 have hI : Function.Injective σ := Function.Involutive.injective hl
 refine ⟨univ.filter (IsAbsGadget D hd x), fun _ h ↦ (mem_filter.mp h).2, ?_⟩
 have hy : #(univ.filter (P (2 * k))) ≤ #(univ.filter (IsAbsGadget D hd x)) := by
  refine card_le_card_of_injOn (fun h ↦ h ∘ σ) ?_ ?_
  ·intro h hh
   rcases (mem_filter.mp hh).2 with ⟨hhinj, hhx, hhmem, hh0, hhadj⟩
   refine mem_filter.mpr ⟨mem_univ _, hhinj.comp hI, fun a ↦ hhx (σ a), ?_, ?_, ?_, ?_⟩
   ·intro i
    have h1 : σ ⟨2 * i.val, by omega⟩ = ⟨2 * (k - 1 - i.val), by omega⟩ :=
     Fin.ext (by dsimp [σ]; omega)
    have h2 : σ ⟨2 * i.val + 1, by omega⟩ = ⟨2 * (k - 1 - i.val) + 1, by omega⟩ :=
     Fin.ext (by dsimp [σ]; omega)
    change D.Adj (h (σ ⟨2 * i.val, by omega⟩)) (h (σ ⟨2 * i.val + 1, by omega⟩))
    rw [h1, h2]; simpa using hhadj ⟨2 * (k - 1 - i.val), by omega⟩ (by dsimp; omega)
   ·intro i
    have h1 : σ ⟨2 * i.val, by omega⟩ = ⟨2 * (k - 1 - (i.val + 1)) + 1 + 1, by omega⟩ :=
     Fin.ext (by dsimp [σ]; omega)
    have h2 : σ ⟨2 * (i.val + 1) + 1, by omega⟩ = ⟨2 * (k - 1 - (i.val + 1)) + 1, by omega⟩ :=
     Fin.ext (by dsimp [σ]; omega)
    change D.Adj (h (σ ⟨2 * i.val, by omega⟩)) (h (σ ⟨2 * (i.val + 1) + 1, by omega⟩))
    rw [h1, h2]
    have hodd : (2 * (k - 1 - (i.val + 1)) + 1) % 2 ≠ 0 := by omega
    simpa [hodd] using hhadj ⟨2 * (k - 1 - (i.val + 1)) + 1, by omega⟩ (by dsimp; omega)
   ·have h1 : σ ⟨2 * (k - 1), by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp [σ]; omega)
    change D.Adj (h (σ ⟨2 * (k - 1), by omega⟩)) x; rw [h1]; exact hh0 (by omega)
   ·have h1 : σ ⟨1, by omega⟩ = ⟨2 * (k - 1) + 1, by omega⟩ := Fin.ext (by dsimp [σ])
    change D.Adj x (h (σ ⟨1, by omega⟩)); rw [h1]
    have hm := hhmem ⟨2 * (k - 1) + 1, by omega⟩
    have hodd : (2 * (k - 1) + 1) % 2 ≠ 0 := by omega
    have ht : k - 1 - (2 * (k - 1) + 1) / 2 = 0 := by omega
    simp only [hodd, ↓reduceIte, ht] at hm; exact (mem_filter.mp hm).2
  ·intro h₁ _ h₂ _ heq; funext a
   simpa [Function.comp_apply, hl] using congrFun heq (σ a)
 rw [← mul_pow, show (ν' / 2) * n = ν' * n / 2 by ring]
 exact hr.trans (Nat.cast_le.mpr hy)

theorem card_resPaths_ge (D : Digraph V) [DecidableRel D.Adj]
  {η₀ τ ν : ℝ} (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτη : 64 * τ ≤ η₀) (hη1 : η₀ ≤ 1 / 2)
  (hexp : ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
   (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
   (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤
    (#(univ.filter fun v ↦ ν * (Fintype.card V : ℝ) ≤ #(S.filter fun u ↦ D.Adj u v)) : ℝ))
  (hdeg : ∀ v : V, η₀ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
   η₀ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ))
  (B : Finset V) (hB : (#B : ℝ) ≤ (ν / 16) * (Fintype.card V : ℝ))
  (L : ℕ) (hL_ge : Nat.ceil (1 / ν) + 1 ≤ L)
  (hn_big : 4 * ((L : ℝ) + 2) / ν ≤ (Fintype.card V : ℝ))
  (u v : V) :
  ∃ S : Finset (Fin L → V), (∀ g ∈ S, IsResPath D B (by omega : 1 ≤ L) u v g) ∧
   (ν / 2) ^ L * (Fintype.card V : ℝ) ^ L ≤ (#S : ℝ) := by
 classical
 set n : ℝ := (Fintype.card V : ℝ)
 have h6 : 1 ≤ L := by omega
 have hz : 4 * ((L : ℝ) + 2) ≤ ν * n := by linarith [(div_le_iff₀ hν0).mp hn_big]
 have ho : 0 < n := by
  have hE : (0 : ℝ) < (L : ℝ) + 2 := by positivity
  nlinarith
 have hC : (#B : ℝ) ≤ ν * n / 16 := by linarith [show (ν / 16) * n = ν * n / 16 by ring]
 have hy : ν * n ≤ η₀ * n := mul_le_mul_of_nonneg_right (by linarith) ho.le
 let v4 : Finset V → Finset V := fun A ↦
  univ.filter fun w ↦ ν * n ≤ (#(A.filter fun z ↦ D.Adj z w) : ℝ)
 let v1 : ℕ → Finset V := fun j ↦ v4^[j] (univ.filter fun w ↦ D.Adj u w)
 have h3 : ∀ j : ℕ, v1 (j + 1) = v4 (v1 j) := fun j ↦ Function.iterate_succ_apply' v4 j _
 have hd : ∀ A : Finset V, (1 - τ) * n < (#A : ℝ) → v4 A = univ := fun A hA ↦
  l8 (fun z w ↦ D.Adj z w)
   (fun w ↦ by rw [← D.inDegree_eq_card_filter w]; exact (hdeg w).2) hA (by nlinarith)
 have hF : η₀ * n ≤ (#(v1 0) : ℝ) := by
  change η₀ * n ≤ (#(univ.filter fun w ↦ D.Adj u w) : ℝ)
  rw [← D.outDegree_eq_card_filter u]; exact (hdeg u).1
 have hf : ∀ j : ℕ, v1 j = univ ∨ (#(v1 0) : ℝ) + (j : ℝ) * (ν * n) ≤ (#(v1 j) : ℝ) := by
  intro j
  induction j with
  | zero => right; simp
  | succ j ih =>
   rcases ih with huniv | hgrow
   ·left; rw [h3]; exact hd (v1 j) (by rw [huniv, card_univ]; nlinarith)
   ·by_cases h4 : (1 - τ) * n < (#(v1 j) : ℝ)
    ·left; rw [h3]; exact hd (v1 j) h4
    ·push Not at h4
     have hk : τ * n ≤ (#(v1 j) : ℝ) := by nlinarith
     have hK : (#(v1 j) : ℝ) + ν * n ≤ (#(v1 (j + 1)) : ℝ) := by
      rw [h3]; exact hexp (v1 j) hk h4
     right; push_cast; linarith
 have hg : v1 (L - 1) = univ := by
  have hl : 1 / ν ≤ ((L - 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  rcases hf (L - 1) with huniv | hgrow
  ·exact huniv
  ·exfalso
   have h1 : n ≤ ((L - 1 : ℕ) : ℝ) * (ν * n) := by
    have := (div_le_iff₀ hν0).mp hl; nlinarith
   have hJ : (#(v1 (L - 1)) : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
   nlinarith
 let P : ∀ s : ℕ, (Fin s → V) → Prop := fun s h ↦ Function.Injective h ∧
  (∀ a : Fin s, h a ∉ B ∧ h a ≠ u ∧ h a ≠ v) ∧
  (∀ a : Fin s, h a ∈ v1 (L - 1 - a.val)) ∧
  (∀ h0 : 0 < s, D.Adj (h ⟨0, h0⟩) v) ∧
  (∀ a : Fin s, ∀ ha : a.val + 1 < s, D.Adj (h ⟨a.val + 1, ha⟩) (h a))
 have he : P 0 Fin.elim0 :=
  ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun h ↦ by omega,
   fun a ↦ Fin.elim0 a⟩
 have hq : ∀ s, s < L → ∀ f : Fin s → V, P s f →
   ν * n / 2 ≤ (#(univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w)) : ℝ) := by
  intro s hs f ⟨hfinj, hfavoid, hfmem, hf0, hfadj⟩
  let v3 : Finset V := B ∪ ({u, v} ∪ univ.image f)
  have hD : (#v3 : ℝ) ≤ (#B : ℝ) + ((s : ℝ) + 2) := by
   have h1 : #v3 ≤ #B + (2 + #(univ.image f)) := (card_union_le B _).trans (Nat.add_le_add_left
     ((card_union_le _ _).trans (Nat.add_le_add_right card_le_two _)) #B)
   have h2 : #(univ.image f) ≤ s := card_image_le.trans (by simp)
   exact_mod_cast (by omega : #v3 ≤ #B + (s + 2))
  have hc : ∀ w : V, w ∉ v3 → w ∈ v1 (L - 1 - s) →
    (s = 0 → D.Adj w v) → (∀ hsp : 0 < s, D.Adj w (f ⟨s - 1, by omega⟩)) →
    P (s + 1) (Fin.snoc f w) := by
   intro w hwF hwMem hw0 hwAdj
   have ht : w ∉ B := fun h ↦ hwF (mem_union_left _ h)
   have hv : w ≠ u := fun h ↦ hwF (mem_union_right _ (mem_union_left _ (by simp [h])))
   have hx : w ≠ v := fun h ↦ hwF (mem_union_right _ (mem_union_left _ (by simp [h])))
   have hu : ∀ a : Fin s, f a ≠ w := fun a h ↦
    hwF (mem_union_right _ (mem_union_right _ (h ▸ mem_image_of_mem f (mem_univ a))))
   refine ⟨l7 hfinj hu, ?_, ?_, ?_, ?_⟩
   ·intro a
    refine Fin.lastCases (by simpa using ⟨ht, hv, hx⟩)
     (fun a' ↦ by simpa using hfavoid a') a
   ·intro a; refine Fin.lastCases (by simpa using hwMem) (fun a' ↦ by simpa using hfmem a') a
   ·intro _
    by_cases hs0 : s = 0
    ·subst hs0
     have h0 : (⟨0, by omega⟩ : Fin 1) = Fin.last 0 := rfl
     rw [h0, Fin.snoc_last]; exact hw0 rfl
    ·have h5 : 0 < s := by omega
     have heq : (⟨0, by omega⟩ : Fin (s + 1)) = (⟨0, h5⟩ : Fin s).castSucc := rfl
     rw [heq, Fin.snoc_castSucc]; exact hf0 h5
   ·intro a ha
    by_cases hG : a.val + 1 = s
    ·have hsp : 0 < s := by omega
     have ha_eq : a = (⟨s - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by dsimp; omega)
     have ha1_eq : (⟨a.val + 1, ha⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by dsimp; omega)
     rw [ha1_eq, Fin.snoc_last, ha_eq, Fin.snoc_castSucc]; exact hwAdj hsp
    ·have h7 : a.val + 1 < s := by omega
     let a' : Fin s := ⟨a.val, by omega⟩
     have ha_eq : a = a'.castSucc := rfl
     have ha1_eq : (⟨a.val + 1, ha⟩ : Fin (s + 1)) = (⟨a.val + 1, h7⟩ : Fin s).castSucc := rfl
     have h1 : Fin.snoc (α := fun _ ↦ V) f w a = f a' := by
      rw [ha_eq, Fin.snoc_castSucc]
     rw [ha1_eq, Fin.snoc_castSucc, h1]
     exact hfadj a' h7
  have h8 : ∀ (Base : Finset V), ν * n ≤ (#Base : ℝ) →
    (∀ w ∈ Base, w ∉ v3 → P (s + 1) (Fin.snoc f w)) →
    ν * n / 2 ≤ (#(univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w)) : ℝ) := by
   intro Base hBase hok
   have hr : Base \ v3 ⊆ univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w) := fun w hw ↦
    mem_filter.mpr ⟨mem_univ _, hok w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2⟩
   have hH := l5 Base v3
   have hI : (#(Base \ v3) : ℝ) ≤ (#(univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w)) : ℝ) :=
    Nat.cast_le.mpr (card_le_card hr)
   have hL : (s : ℝ) + 2 ≤ (L : ℝ) + 2 := by exact_mod_cast (by omega : s + 2 ≤ L + 2)
   linarith
  by_cases hs0 : s = 0
  ·subst hs0
   refine h8 (univ.filter fun w ↦ D.Adj w v)
    (hy.trans (by rw [← D.inDegree_eq_card_filter v]; exact (hdeg v).2))
    (fun w hw hwnF ↦ hc w hwnF (by simp [hg])
     (fun _ ↦ (mem_filter.mp hw).2) (fun h ↦ by omega))
  ·have h9 := hfmem ⟨s - 1, by omega⟩
   rw [show L - 1 - (s - 1) = (L - 1 - s) + 1 by omega, h3] at h9
   exact h8 ((v1 (L - 1 - s)).filter fun w ↦ D.Adj w (f ⟨s - 1, by omega⟩))
    (mem_filter.mp h9).2
    (fun w hw hwnF ↦ hc w hwnF (mem_filter.mp hw).1
     (fun h ↦ (hs0 h).elim) (fun _ ↦ (mem_filter.mp hw).2))
 have hi := l9 P (M := ν * n / 2) (by positivity) he hq
 let v2 : Fin L → Fin L := fun a ↦ ⟨L - 1 - a.val, by omega⟩
 have hb : ∀ a : Fin L, v2 (v2 a) = a := fun a ↦ Fin.ext (by dsimp [v2]; omega)
 have hp : Function.Injective v2 := Function.Involutive.injective hb
 refine ⟨univ.filter (IsResPath D B h6 u v), fun _ h ↦ (mem_filter.mp h).2, ?_⟩
 have hn : #(univ.filter (P L)) ≤ #(univ.filter (IsResPath D B h6 u v)) := by
  refine card_le_card_of_injOn (fun h ↦ h ∘ v2) ?_ ?_
  ·intro h hh
   rcases (mem_filter.mp hh).2 with ⟨hhinj, hhav, hhmem, hh0, hhadj⟩
   refine mem_filter.mpr ⟨mem_univ _, hhinj.comp hp, fun a ↦ hhav (v2 a), ?_, ?_, ?_⟩
   ·have h1 : v2 ⟨0, by omega⟩ = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp [v2])
    change D.Adj u (h (v2 ⟨0, by omega⟩)); rw [h1]
    have hm := hhmem ⟨L - 1, by omega⟩
    have hj : L - 1 - (L - 1) = 0 := by omega
    rw [hj] at hm; exact (mem_filter.mp hm).2
   ·intro i
    have h1 : v2 ⟨i.val, by omega⟩ = ⟨L - 1 - (i.val + 1) + 1, by omega⟩ :=
     Fin.ext (by dsimp [v2]; omega)
    have h2 : v2 ⟨i.val + 1, by omega⟩ = ⟨L - 1 - (i.val + 1), by omega⟩ := rfl
    change D.Adj (h (v2 ⟨i.val, by omega⟩)) (h (v2 ⟨i.val + 1, by omega⟩))
    rw [h1, h2]; exact hhadj ⟨L - 1 - (i.val + 1), by omega⟩ (by dsimp; omega)
   ·have h1 : v2 ⟨L - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp [v2]; omega)
    change D.Adj (h (v2 ⟨L - 1, by omega⟩)) v; rw [h1]; exact hh0 (by omega)
  ·intro h₁ _ h₂ _ heq; funext a
   simpa [Function.comp_apply, hb] using congrFun heq (v2 a)
 rw [← mul_pow, show (ν / 2) * n = ν * n / 2 by ring]
 exact hi.trans (Nat.cast_le.mpr hn)
end GadgetCounting
end Digraph
