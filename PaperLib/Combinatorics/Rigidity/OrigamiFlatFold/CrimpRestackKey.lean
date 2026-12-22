module

public import PaperLib.Combinatorics.OrigamiFlatFold.CrimpInsert
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Finset.Sort

/-!
# Flat-Foldable Single-Vertex Origami: 3-Bucket Restacking Key and Order

Definitions and structural order lemmas for the backward 3-bucket lexicographic restacking
construction in exact single-vertex crimp reduction:
- `permOfInjectiveKey` turning any injective key into a permutation preserving `<`, betweenness,
  and `IntervalsCross`,
- `restackBucket` assigning every kept sector to bucket `0`, `1` (sector `0`), or `2`,
- bucket elimination lemmas (`restackBucket_eq_zero_elim`, `restackBucket_eq_two_elim`),
- endpoint bounds (`restack_endpoint_props`), pair separation (`restack_pair_two_zero`),
- component-locking lemmas (`restack_G1L_lock`, `restack_G2R_lock`),
- boundary bucket characterizations (`restackBucket_ulast_iff`, `restackBucket_u1_iff`),
- and the key monotonicity equivalence (`restackKey_crease_lt_iff`).

## Main declarations

- `permOfInjectiveKey`, `permOfInjectiveKey_lt_iff`, `permOfInjectiveKey_between_iff`,
  `permOfInjectiveKey_intervalsCross_iff`.
- `restackBucket`, `restackKey`, `restackSecOf`.
- `restackBucket_eq_zero_elim`, `restackBucket_eq_two_elim`, `restack_endpoint_props`,
  `restack_pair_two_zero`, `restack_G1L_lock`, `restack_G2R_lock`, `restack_no_two_to_zero_crease`,
  `restackBucket_ulast_iff`, `restackBucket_u1_iff`, `restackKey_crease_lt_iff`.
-/

public section

namespace PaperLib.OrigamiFlatFold

open _root_.OrigamiFlatFold

section PermOfInjectiveKey

/-- Turn an injective key `Fin m → β` into a permutation `Equiv.Perm (Fin m)` matching `<`. -/
noncomputable def permOfInjectiveKey {m : ℕ} {β : Type*} [LinearOrder β]
    (key : Fin m → β) (hinj : Function.Injective key) : Equiv.Perm (Fin m) := by
  classical
  let s : Finset β := Finset.univ.image key
  have hs : s.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let eKey : Fin m ≃ s := Equiv.ofBijective
    (fun u ↦ ⟨key u, Finset.mem_image_of_mem key (Finset.mem_univ u)⟩)
    ⟨fun u v h ↦ hinj (congrArg Subtype.val h),
      fun ⟨y, hy⟩ ↦ by rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩⟩
  exact eKey.trans (s.orderIsoOfFin hs).symm.toEquiv

/-- `permOfInjectiveKey` preserves strict order with respect to `key`. -/
lemma permOfInjectiveKey_lt_iff {m : ℕ} {β : Type*} [LinearOrder β]
    {key : Fin m → β} (hinj : Function.Injective key) (u v : Fin m) :
    permOfInjectiveKey key hinj u < permOfInjectiveKey key hinj v ↔ key u < key v := by
  classical
  let s : Finset β := Finset.univ.image key
  have hs : s.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  change (s.orderIsoOfFin hs).symm ⟨key u, Finset.mem_image_of_mem key (Finset.mem_univ u)⟩ <
    (s.orderIsoOfFin hs).symm ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩ ↔
    key u < key v
  rw [OrderIso.lt_iff_lt]; rfl

/-- `permOfInjectiveKey` preserves strict betweenness. -/
lemma permOfInjectiveKey_between_iff {m : ℕ} {β : Type*} [LinearOrder β]
    {key : Fin m → β} (hinj : Function.Injective key) (a b c : Fin m) :
    (min (permOfInjectiveKey key hinj a) (permOfInjectiveKey key hinj b) <
        permOfInjectiveKey key hinj c ∧
      permOfInjectiveKey key hinj c <
        max (permOfInjectiveKey key hinj a) (permOfInjectiveKey key hinj b)) ↔
      (min (key a) (key b) < key c ∧ key c < max (key a) (key b)) := by
  let τ := permOfInjectiveKey key hinj
  have hm : StrictMono (fun r ↦ key (τ.symm r)) := fun r₁ r₂ hr ↦
    (permOfInjectiveKey_lt_iff hinj (τ.symm r₁) (τ.symm r₂)).mp (by simpa [τ] using hr)
  conv_rhs =>
    rw [show key a = (fun r ↦ key (τ.symm r)) (τ a) by simp [τ],
      show key b = (fun r ↦ key (τ.symm r)) (τ b) by simp [τ],
      show key c = (fun r ↦ key (τ.symm r)) (τ c) by simp [τ],
      ← hm.monotone.map_min, ← hm.monotone.map_max, hm.lt_iff_lt, hm.lt_iff_lt]

/-- `permOfInjectiveKey` preserves `IntervalsCross`. -/
lemma permOfInjectiveKey_intervalsCross_iff {m : ℕ} {β : Type*} [LinearOrder β]
    {key : Fin m → β} (hinj : Function.Injective key) (a b c d : Fin m) :
    IntervalsCross (permOfInjectiveKey key hinj a) (permOfInjectiveKey key hinj b)
        (permOfInjectiveKey key hinj c) (permOfInjectiveKey key hinj d) ↔
      IntervalsCross (key a) (key b) (key c) (key d) := by
  let τ := permOfInjectiveKey key hinj
  have hm : StrictMono (fun r ↦ key (τ.symm r)) := fun r₁ r₂ hr ↦
    (permOfInjectiveKey_lt_iff hinj (τ.symm r₁) (τ.symm r₂)).mp (by simpa [τ] using hr)
  conv_rhs =>
    rw [show key a = (fun r ↦ key (τ.symm r)) (τ a) by simp [τ],
      show key b = (fun r ↦ key (τ.symm r)) (τ b) by simp [τ],
      show key c = (fun r ↦ key (τ.symm r)) (τ c) by simp [τ],
      show key d = (fun r ↦ key (τ.symm r)) (τ d) by simp [τ],
      intervalsCross_map_iff hm]

end PermOfInjectiveKey

section RestackDefs
variable {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- The 3-bucket assignment used to restack kept sectors when crimping a valley-mountain weak local
minimum at sector `1` (`σ 0 < σ 1 < σ 2` with `p 0 ≤ p 2 < p 1 ≤ p 3`). -/
noncomputable def restackBucket {n : ℕ} (hn2 : 2 ≤ n) (α : Fin (2 * n) → R)
    (σ : Equiv.Perm (Fin (2 * n))) (u : Fin (2 * (n - 1))) : Fin 3 := by
  classical
  let h2n : 0 < 2 * n := by omega
  let p := foldedCreasePos α
  let k := crimpKeepIdx hn2 u
  exact
    if u.val = 0 then 1
    else if σ k < σ ⟨0, h2n⟩ then 0
    else if σ ⟨2, by omega⟩ < σ k then 2
    else if σ k < σ ⟨1, by omega⟩ then
      (if max (p k) (p (cyclicSucc h2n k)) ≤ p ⟨1, by omega⟩ then 2 else 0)
    else
      (if max (p k) (p (cyclicSucc h2n k)) ≤ p ⟨2, by omega⟩ then 2 else 0)

/-- Lexicographic restacking key `(restackBucket hn2 α σ u, σ (crimpKeepIdx hn2 u))`. -/
@[expose] noncomputable def restackKey {n : ℕ} (hn2 : 2 ≤ n) (α : Fin (2 * n) → R)
    (σ : Equiv.Perm (Fin (2 * n))) (u : Fin (2 * (n - 1))) : Fin 3 ×ₗ Fin (2 * n) :=
  toLex (restackBucket hn2 α σ u, σ (crimpKeepIdx hn2 u))

/-- Original sector corresponding to endpoint `x` of kept crease `e`: sector `0` of crease `1` maps
to original sector `2`, and all other pairs map to `crimpKeepIdx hn2 x`. -/
def restackSecOf {n : ℕ} (hn2 : 2 ≤ n) (e x : Fin (2 * (n - 1))) : Fin (2 * n) :=
  if e.val = 1 ∧ x.val = 0 then ⟨2, by omega⟩ else crimpKeepIdx hn2 x

@[simp] lemma restackBucket_zero {n : ℕ} (hn2 : 2 ≤ n) (α : Fin (2 * n) → R)
    (σ : Equiv.Perm (Fin (2 * n))) :
    restackBucket hn2 α σ ⟨0, by omega⟩ = 1 := by
  simp [restackBucket]

lemma restackBucket_ne_one {n : ℕ} (hn2 : 2 ≤ n) (α : Fin (2 * n) → R)
    (σ : Equiv.Perm (Fin (2 * n))) {u : Fin (2 * (n - 1))} (hu0 : u.val ≠ 0) :
    restackBucket hn2 α σ u = 0 ∨ restackBucket hn2 α σ u = 2 := by
  classical
  simp only [restackBucket, hu0, ↓reduceIte]; split_ifs <;> simp

lemma restackBucket_eq_one_iff {n : ℕ} (hn2 : 2 ≤ n) (α : Fin (2 * n) → R)
    (σ : Equiv.Perm (Fin (2 * n))) (u : Fin (2 * (n - 1))) :
    restackBucket hn2 α σ u = 1 ↔ u = ⟨0, by omega⟩ :=
  ⟨fun h1 ↦ by
    by_contra hu0
    rcases restackBucket_ne_one hn2 α σ (fun h ↦ hu0 (Fin.ext h)) with h | h <;>
      rw [h] at h1 <;> exact absurd h1 (by decide),
   fun h ↦ h ▸ restackBucket_zero hn2 α σ⟩

lemma restackKey_def {n : ℕ} (hn2 : 2 ≤ n) (α : Fin (2 * n) → R)
    (σ : Equiv.Perm (Fin (2 * n))) (u : Fin (2 * (n - 1))) :
    restackKey hn2 α σ u = toLex (restackBucket hn2 α σ u, σ (crimpKeepIdx hn2 u)) := rfl

lemma restackKey_injective {n : ℕ} (hn2 : 2 ≤ n) (α : Fin (2 * n) → R)
    (σ : Equiv.Perm (Fin (2 * n))) : Function.Injective (restackKey hn2 α σ) :=
  fun _ _ h ↦ crimpKeepIdx_injective hn2 (σ.injective (congrArg (fun x ↦ (ofLex x).2) h))

lemma restackKey_lt_iff {n : ℕ} (hn2 : 2 ≤ n) (α : Fin (2 * n) → R)
    (σ : Equiv.Perm (Fin (2 * n))) (u v : Fin (2 * (n - 1))) :
    restackKey hn2 α σ u < restackKey hn2 α σ v ↔
      restackBucket hn2 α σ u < restackBucket hn2 α σ v ∨
        (restackBucket hn2 α σ u = restackBucket hn2 α σ v ∧
          σ (crimpKeepIdx hn2 u) < σ (crimpKeepIdx hn2 v)) :=
  Prod.Lex.lt_iff (x := restackKey hn2 α σ u) (y := restackKey hn2 α σ v)

@[simp] lemma restackSecOf_pred {n : ℕ} (hn2 : 2 ≤ n) (e : Fin (2 * (n - 1))) :
    restackSecOf hn2 e (cyclicPred (by omega) e) =
      cyclicPred (by omega) (crimpKeepIdx hn2 e) := by
  dsimp only [restackSecOf]
  by_cases he1 : e.val = 1
  · have he : e = ⟨1, by omega⟩ := Fin.ext he1
    have hpred1' : cyclicPred (by omega : 0 < 2 * (n - 1)) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp [cyclicPred_val, show 1 + 2 * (n - 1) - 1 = 2 * (n - 1) by omega]
    have hpred3 : cyclicPred (by omega : 0 < 2 * n) ⟨3, by omega⟩ = ⟨2, by omega⟩ := by
      ext; simp only [cyclicPred_val]
      rw [show 3 + 2 * n - 1 = 2 + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [he, hpred1', crimpKeepIdx_succ, hpred3]; simp
  · simp [he1, cyclicPred_crimpKeepIdx_of_ne_one hn2 he1]

@[simp] lemma restackSecOf_self {n : ℕ} (hn2 : 2 ≤ n) (e : Fin (2 * (n - 1))) :
    restackSecOf hn2 e e = crimpKeepIdx hn2 e := by
  dsimp only [restackSecOf]; split_ifs with h; · omega
  · rfl

lemma restackSecOf_of_ne_one {n : ℕ} (hn2 : 2 ≤ n) {e : Fin (2 * (n - 1))} (he1 : e.val ≠ 1)
    (x : Fin (2 * (n - 1))) :
    restackSecOf hn2 e x = crimpKeepIdx hn2 x := by
  simp [restackSecOf, he1]

lemma restackSecOf_of_x_ne_zero {n : ℕ} (hn2 : 2 ≤ n) (e : Fin (2 * (n - 1)))
    {x : Fin (2 * (n - 1))} (hx0 : x.val ≠ 0) :
    restackSecOf hn2 e x = crimpKeepIdx hn2 x := by
  simp [restackSecOf, hx0]

@[simp] lemma restackSecOf_one_zero {n : ℕ} (hn2 : 2 ≤ n) :
    restackSecOf hn2 ⟨1, by omega⟩ ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
  simp [restackSecOf]

lemma restack_kept_ne_012 {n : ℕ} (hn2 : 2 ≤ n) (σ : Equiv.Perm (Fin (2 * n)))
    {u : Fin (2 * (n - 1))} (hu0 : u.val ≠ 0) :
    σ (crimpKeepIdx hn2 u) ≠ σ ⟨0, by omega⟩ ∧
      σ (crimpKeepIdx hn2 u) ≠ σ ⟨1, by omega⟩ ∧
      σ (crimpKeepIdx hn2 u) ≠ σ ⟨2, by omega⟩ :=
  ⟨fun h ↦ hu0 (congrArg Fin.val (crimpKeepIdx_injective hn2
      ((σ.injective h).trans (crimpKeepIdx_zero hn2).symm))),
    fun h ↦ crimpKeepIdx_ne_one hn2 u (σ.injective h),
    fun h ↦ crimpKeepIdx_ne_two hn2 u (σ.injective h)⟩

lemma restack_e_of_u0 {n : ℕ} (hn2 : 2 ≤ n) (e : Fin (2 * (n - 1)))
    (h : ⟨0, by omega⟩ = cyclicPred (by omega) e ∨ ⟨0, by omega⟩ = e) :
    e = ⟨0, by omega⟩ ∨ e = ⟨1, by omega⟩ := by
  rcases h with h | h
  · right
    have hsucc0' : cyclicSucc (by omega : 0 < 2 * (n - 1)) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      ext; simp [Nat.mod_eq_of_lt (show 1 < 2 * (n - 1) by omega)]
    have := congrArg (cyclicSucc (by omega)) h
    simp only [cyclicSucc_cyclicPred, hsucc0'] at this; exact this.symm
  · left; exact h.symm

lemma restack_ne_zero_of_pair {n : ℕ} (hn2 : 2 ≤ n) {e z : Fin (2 * (n - 1))}
    (he0 : e ≠ ⟨0, by omega⟩) (he1 : e ≠ ⟨1, by omega⟩)
    (hz : z = cyclicPred (by omega) e ∨ z = e) : z.val ≠ 0 := fun h ↦ by
  have hu : ⟨0, by omega⟩ = cyclicPred (by omega) e ∨ ⟨0, by omega⟩ = e := by
    rcases hz with rfl | rfl
    · exact Or.inl (Fin.ext h).symm
    · exact Or.inr (Fin.ext h).symm
  rcases restack_e_of_u0 hn2 e hu with h0 | h1
  · exact he0 h0
  · exact he1 h1

lemma restack_valley_order {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) :
    σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ ∧ σ ⟨1, by omega⟩ < σ ⟨2, by omega⟩ := by
  have hpred1 : cyclicPred (by omega : 0 < 2 * n) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp [cyclicPred_val, show 1 + 2 * n - 1 = 2 * n by omega]
  have hpred2 : cyclicPred (by omega : 0 < 2 * n) ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
    ext; simp only [cyclicPred_val]
    rw [show 2 + 2 * n - 1 = 1 + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · have hs := hσ.sign_iff ⟨1, by omega⟩; rw [hpred1] at hs
    exact hs.mp (by change (-1 : ℤ) ^ 1 * (f ⟨1, by omega⟩).toInt = 1; rw [hf1]; decide)
  · have hs := hσ.sign_iff ⟨2, by omega⟩; rw [hpred2] at hs
    exact hs.mp (by change (-1 : ℤ) ^ 2 * (f ⟨2, by omega⟩).toInt = 1; rw [hf2]; decide)

private lemma restack_G1_dich {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hσ : IsFlatVertexLayering (by omega) α f σ)
    (hσ01 : σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩) {k : Fin (2 * n)}
    (hk0 : σ ⟨0, by omega⟩ < σ k) (hk1 : σ k < σ ⟨1, by omega⟩) :
    max (foldedCreasePos α k) (foldedCreasePos α (cyclicSucc (by omega) k)) ≤
        foldedCreasePos α ⟨1, by omega⟩ ∨
      foldedCreasePos α ⟨1, by omega⟩ ≤
        min (foldedCreasePos α k) (foldedCreasePos α (cyclicSucc (by omega) k)) := by
  by_contra h; push Not at h
  have hpred1 : cyclicPred (by omega : 0 < 2 * n) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp [cyclicPred_val, show 1 + 2 * n - 1 = 2 * n by omega]
  have hnp := hσ.no_piercing (i := ⟨1, by omega⟩) (j := k) ⟨h.2, h.1⟩
  rw [hpred1, min_eq_left (le_of_lt hσ01), max_eq_right (le_of_lt hσ01)] at hnp
  exact hnp ⟨hk0, hk1⟩

private lemma restack_G2_dich {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hσ : IsFlatVertexLayering (by omega) α f σ)
    (hσ12 : σ ⟨1, by omega⟩ < σ ⟨2, by omega⟩) {k : Fin (2 * n)}
    (hk1 : σ ⟨1, by omega⟩ < σ k) (hk2 : σ k < σ ⟨2, by omega⟩) :
    max (foldedCreasePos α k) (foldedCreasePos α (cyclicSucc (by omega) k)) ≤
        foldedCreasePos α ⟨2, by omega⟩ ∨
      foldedCreasePos α ⟨2, by omega⟩ ≤
        min (foldedCreasePos α k) (foldedCreasePos α (cyclicSucc (by omega) k)) := by
  by_contra h; push Not at h
  have hpred2 : cyclicPred (by omega : 0 < 2 * n) ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
    ext; simp only [cyclicPred_val]
    rw [show 2 + 2 * n - 1 = 1 + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hnp := hσ.no_piercing (i := ⟨2, by omega⟩) (j := k) ⟨h.2, h.1⟩
  rw [hpred2, min_eq_left (le_of_lt hσ12), max_eq_right (le_of_lt hσ12)] at hnp
  exact hnp ⟨hk1, hk2⟩

/-- Geometric case split for a nonzero kept sector assigned to bucket `0`. -/
lemma restackBucket_eq_zero_elim {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) {u : Fin (2 * (n - 1))}
    (hu0 : u.val ≠ 0) (hbu : restackBucket hn2 α σ u = 0) :
    let h2n : 0 < 2 * n := by omega
    let p := foldedCreasePos α
    let k := crimpKeepIdx hn2 u
    σ k < σ ⟨0, h2n⟩ ∨
    (σ ⟨0, h2n⟩ < σ k ∧ σ k < σ ⟨1, by omega⟩ ∧
      p ⟨1, by omega⟩ ≤ min (p k) (p (cyclicSucc h2n k))) ∨
    (σ ⟨1, by omega⟩ < σ k ∧ σ k < σ ⟨2, by omega⟩ ∧
      p ⟨2, by omega⟩ ≤ min (p k) (p (cyclicSucc h2n k))) := by
  classical
  dsimp only; set k := crimpKeepIdx hn2 u; set p := foldedCreasePos α
  obtain ⟨hσ01, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  obtain ⟨hne0, hne1, hne2⟩ := restack_kept_ne_012 hn2 σ hu0
  have hdef : restackBucket hn2 α σ u =
      if σ k < σ ⟨0, by omega⟩ then 0 else if σ ⟨2, by omega⟩ < σ k then 2
      else if σ k < σ ⟨1, by omega⟩ then
        (if max (p k) (p (cyclicSucc (by omega) k)) ≤ p ⟨1, by omega⟩ then 2 else 0)
      else (if max (p k) (p (cyclicSucc (by omega) k)) ≤ p ⟨2, by omega⟩ then 2 else 0) := by
    simp only [restackBucket, hu0, ↓reduceIte]; rfl
  by_cases hlt0 : σ k < σ ⟨0, by omega⟩
  · exact Or.inl hlt0
  · have hgt0 : σ ⟨0, by omega⟩ < σ k := lt_of_le_of_ne (not_lt.mp hlt0) hne0.symm
    by_cases hgt2 : σ ⟨2, by omega⟩ < σ k
    · rw [hdef] at hbu; simp [hlt0, hgt2] at hbu
    · have hlt2 : σ k < σ ⟨2, by omega⟩ := lt_of_le_of_ne (not_lt.mp hgt2) hne2
      by_cases hlt1 : σ k < σ ⟨1, by omega⟩
      · by_cases hm1 : max (p k) (p (cyclicSucc (by omega) k)) ≤ p ⟨1, by omega⟩
        · rw [hdef] at hbu; simp [hlt0, hgt2, hlt1, hm1] at hbu
        · exact Or.inr (Or.inl ⟨hgt0, hlt1,
            (restack_G1_dich hn2 hσ hσ01 hgt0 hlt1).resolve_left hm1⟩)
      · have hgt1 : σ ⟨1, by omega⟩ < σ k := lt_of_le_of_ne (not_lt.mp hlt1) hne1.symm
        by_cases hm2 : max (p k) (p (cyclicSucc (by omega) k)) ≤ p ⟨2, by omega⟩
        · rw [hdef] at hbu; simp [hlt0, hgt2, hlt1, hm2] at hbu
        · exact Or.inr (Or.inr ⟨hgt1, hlt2,
            (restack_G2_dich hn2 hσ hσ12 hgt1 hlt2).resolve_left hm2⟩)

/-- Geometric case split for a nonzero kept sector assigned to bucket `2`. -/
lemma restackBucket_eq_two_elim {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {σ : Equiv.Perm (Fin (2 * n))} {u : Fin (2 * (n - 1))}
    (hu0 : u.val ≠ 0) (hbu : restackBucket hn2 α σ u = 2) :
    let h2n : 0 < 2 * n := by omega
    let p := foldedCreasePos α
    let k := crimpKeepIdx hn2 u
    σ ⟨2, by omega⟩ < σ k ∨
    (σ ⟨0, h2n⟩ < σ k ∧ σ k < σ ⟨1, by omega⟩ ∧
      max (p k) (p (cyclicSucc h2n k)) ≤ p ⟨1, by omega⟩) ∨
    (σ ⟨1, by omega⟩ < σ k ∧ σ k < σ ⟨2, by omega⟩ ∧
      max (p k) (p (cyclicSucc h2n k)) ≤ p ⟨2, by omega⟩) := by
  classical
  dsimp only; set k := crimpKeepIdx hn2 u; set p := foldedCreasePos α
  obtain ⟨hne0, hne1, hne2⟩ := restack_kept_ne_012 hn2 σ hu0
  have hdef : restackBucket hn2 α σ u =
      if σ k < σ ⟨0, by omega⟩ then 0 else if σ ⟨2, by omega⟩ < σ k then 2
      else if σ k < σ ⟨1, by omega⟩ then
        (if max (p k) (p (cyclicSucc (by omega) k)) ≤ p ⟨1, by omega⟩ then 2 else 0)
      else (if max (p k) (p (cyclicSucc (by omega) k)) ≤ p ⟨2, by omega⟩ then 2 else 0) := by
    simp only [restackBucket, hu0, ↓reduceIte]; rfl
  by_cases hlt0 : σ k < σ ⟨0, by omega⟩
  · rw [hdef] at hbu; simp [hlt0] at hbu
  · have hgt0 : σ ⟨0, by omega⟩ < σ k := lt_of_le_of_ne (not_lt.mp hlt0) hne0.symm
    by_cases hgt2 : σ ⟨2, by omega⟩ < σ k
    · exact Or.inl hgt2
    · have hlt2 : σ k < σ ⟨2, by omega⟩ := lt_of_le_of_ne (not_lt.mp hgt2) hne2
      by_cases hlt1 : σ k < σ ⟨1, by omega⟩
      · by_cases hm1 : max (p k) (p (cyclicSucc (by omega) k)) ≤ p ⟨1, by omega⟩
        · exact Or.inr (Or.inl ⟨hgt0, hlt1, hm1⟩)
        · rw [hdef] at hbu; simp [hlt0, hgt2, hlt1, hm1] at hbu
      · have hgt1 : σ ⟨1, by omega⟩ < σ k := lt_of_le_of_ne (not_lt.mp hlt1) hne1.symm
        by_cases hm2 : max (p k) (p (cyclicSucc (by omega) k)) ≤ p ⟨2, by omega⟩
        · exact Or.inr (Or.inr ⟨hgt1, hlt2, hm2⟩)
        · rw [hdef] at hbu; simp [hlt0, hgt2, hlt1, hm2] at hbu

end RestackDefs

section RestackOrdered
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

private lemma foldedCreasePos_sector_even_lt {n : ℕ} (hn : 0 < n) {α : Fin (2 * n) → R}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α) {k : Fin (2 * n)}
    (he : Even (k : ℕ)) :
    foldedCreasePos α k < foldedCreasePos α (cyclicSucc (by omega) k) := by
  have hsub := foldedCreasePos_cyclicSucc_sub hn hK k
  rw [he.neg_one_pow, one_zsmul] at hsub
  exact lt_of_sub_pos (by rw [hsub]; exact hpos k)

private lemma foldedCreasePos_sector_odd_lt {n : ℕ} (hn : 0 < n) {α : Fin (2 * n) → R}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α) {k : Fin (2 * n)}
    (ho : Odd (k : ℕ)) :
    foldedCreasePos α (cyclicSucc (by omega) k) < foldedCreasePos α k := by
  have hsub := foldedCreasePos_cyclicSucc_sub hn hK k
  rw [ho.neg_one_pow, neg_one_zsmul] at hsub
  have hsub' : foldedCreasePos α k - foldedCreasePos α (cyclicSucc (by omega) k) = α k := by
    simpa [neg_sub] using congrArg Neg.neg hsub
  exact lt_of_sub_pos (by rw [hsub']; exact hpos k)

/-- Endpoint bounds for a nonzero kept sector `x` adjacent to kept crease `e`: `p (keep e)` lies in
the closed span `[min, max]` of sector `keep x`, strictly below `max` for even `keep e` and strictly
above `min` for odd `keep e`. -/
lemma restack_endpoint_props {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (e x : Fin (2 * (n - 1))) (hxe : x = cyclicPred (by omega) e ∨ x = e) (hx0 : x.val ≠ 0) :
    let h2n : 0 < 2 * n := by omega
    let p := foldedCreasePos α
    let ke := crimpKeepIdx hn2 e
    let kx := crimpKeepIdx hn2 x
    min (p kx) (p (cyclicSucc h2n kx)) ≤ p ke ∧
    p ke ≤ max (p kx) (p (cyclicSucc h2n kx)) ∧
    (Even (ke : ℕ) → p ke < max (p kx) (p (cyclicSucc h2n kx))) ∧
    (Odd (ke : ℕ) → min (p kx) (p (cyclicSucc h2n kx)) < p ke) := by
  dsimp only; set ke := crimpKeepIdx hn2 e; set kx := crimpKeepIdx hn2 x
  rcases hxe with rfl | rfl
  · have hsucc_x : cyclicSucc (by omega) kx = ke := by
      have := crimpKeepIdx_cyclicSucc hn2 (cyclicPred (by omega) e)
      simp only [hx0, ↓reduceIte, cyclicSucc_cyclicPred] at this; exact this.symm
    have hpar_x : Even (ke : ℕ) ↔ Odd (kx : ℕ) := by
      have hneg := neg_one_pow_cyclicSucc (by omega : 0 < n) kx; rw [hsucc_x] at hneg
      rcases Nat.even_or_odd (ke : ℕ) with he | ho <;>
        rcases Nat.even_or_odd (kx : ℕ) with he' | ho'
      · rw [he.neg_one_pow, he'.neg_one_pow] at hneg; omega
      · simp [he, ho']
      · simp [Nat.not_even_iff_odd.mpr ho, Nat.not_odd_iff_even.mpr he']
      · rw [ho.neg_one_pow, ho'.neg_one_pow] at hneg; omega
    refine ⟨by rw [← hsucc_x]; exact min_le_right _ _,
      by rw [← hsucc_x]; exact le_max_right _ _,
      fun he ↦ by
        have h := foldedCreasePos_sector_odd_lt (by omega) hpos hK (hpar_x.mp he)
        rw [hsucc_x] at h; exact lt_of_lt_of_le h (le_max_left _ _),
      fun ho ↦ by
        have he' : Even (kx : ℕ) := by
          rcases Nat.even_or_odd (kx : ℕ) with h | h
          · exact h
          · exact absurd (hpar_x.mpr h) (Nat.not_even_iff_odd.mpr ho)
        have h := foldedCreasePos_sector_even_lt (by omega) hpos hK he'
        rw [hsucc_x] at h; exact lt_of_le_of_lt (min_le_left _ _) h⟩
  · exact ⟨min_le_left _ _, le_max_left _ _,
      fun he ↦ lt_of_lt_of_le (foldedCreasePos_sector_even_lt (by omega) hpos hK he)
        (le_max_right _ _),
      fun ho ↦ lt_of_le_of_lt (min_le_right _ _)
        (foldedCreasePos_sector_odd_lt (by omega) hpos hK ho)⟩

/-- If `x` (bucket `2`) and `y` (bucket `0`) belong to same-parity, same-position creases with
`σ (keep x) < σ (keep y)`, then `x` must lie in the `(σ 0, σ 1)` left sub-gap and `y` in the
`(σ 1, σ 2)` right sub-gap. -/
lemma restack_pair_two_zero {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ)
    {ex x ey y : Fin (2 * (n - 1))}
    (hx : x = cyclicPred (by omega) ex ∨ x = ex) (hy : y = cyclicPred (by omega) ey ∨ y = ey)
    (hx0 : x.val ≠ 0) (hy0 : y.val ≠ 0)
    (hevxy : Even ((crimpKeepIdx hn2 ex : ℕ) + (crimpKeepIdx hn2 ey : ℕ)))
    (hpxy : foldedCreasePos α (crimpKeepIdx hn2 ex) = foldedCreasePos α (crimpKeepIdx hn2 ey))
    (hbx : restackBucket hn2 α σ x = 2) (hby : restackBucket hn2 α σ y = 0)
    (hlt : σ (crimpKeepIdx hn2 x) < σ (crimpKeepIdx hn2 y)) :
    let h2n : 0 < 2 * n := by omega
    let p := foldedCreasePos α
    σ ⟨0, h2n⟩ < σ (crimpKeepIdx hn2 x) ∧ σ (crimpKeepIdx hn2 x) < σ ⟨1, by omega⟩ ∧
      max (p (crimpKeepIdx hn2 x)) (p (cyclicSucc h2n (crimpKeepIdx hn2 x))) ≤ p ⟨1, by omega⟩ ∧
    σ ⟨1, by omega⟩ < σ (crimpKeepIdx hn2 y) ∧ σ (crimpKeepIdx hn2 y) < σ ⟨2, by omega⟩ ∧
      p ⟨2, by omega⟩ ≤ min (p (crimpKeepIdx hn2 y)) (p (cyclicSucc h2n (crimpKeepIdx hn2 y))) := by
  dsimp only
  obtain ⟨hσ01, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hσ02 : σ ⟨0, by omega⟩ < σ ⟨2, by omega⟩ := lt_trans hσ01 hσ12
  obtain ⟨_, hle_max_x, hsev_x, _⟩ := restack_endpoint_props hn2 hpos hK ex x hx hx0
  obtain ⟨hmin_y_le, _, _, hsod_y⟩ := restack_endpoint_props hn2 hpos hK ey y hy hy0
  have hpar_eq : Even (crimpKeepIdx hn2 ex : ℕ) ↔ Even (crimpKeepIdx hn2 ey : ℕ) := by
    rwa [Nat.even_add] at hevxy
  have hsame_q_absurd : ∀ q : R,
      max (foldedCreasePos α (crimpKeepIdx hn2 x))
        (foldedCreasePos α (cyclicSucc (by omega) (crimpKeepIdx hn2 x))) ≤ q →
      q ≤ min (foldedCreasePos α (crimpKeepIdx hn2 y))
        (foldedCreasePos α (cyclicSucc (by omega) (crimpKeepIdx hn2 y))) → False := by
    intro q hxq hyq
    rcases Nat.even_or_odd (crimpKeepIdx hn2 ex : ℕ) with he | ho
    · exact not_lt.mpr (le_trans hxq (le_trans hyq (hpxy ▸ hmin_y_le))) (hsev_x he)
    · have ho' : Odd (crimpKeepIdx hn2 ey : ℕ) :=
        Nat.not_even_iff_odd.mp fun he ↦ Nat.not_even_iff_odd.mpr ho (hpar_eq.mpr he)
      exact not_lt.mpr (le_trans (hpxy ▸ hle_max_x) (le_trans hxq hyq)) (hsod_y ho')
  rcases restackBucket_eq_two_elim hn2 hx0 hbx with hx2 | ⟨hx0', hx1', hxm⟩ | ⟨hx1', hx2', hxm⟩ <;>
    rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hy0 hby with
      hy0' | ⟨hy0', hy1', hym⟩ | ⟨hy1', hy2', hym⟩
  · exact absurd (lt_trans (lt_trans hσ02 (lt_trans hx2 hlt)) hy0') (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans hσ12 (lt_trans hx2 hlt)) hy1') (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans hx2 hlt) hy2') (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans hx0' hlt) hy0') (lt_irrefl _)
  · exact False.elim (hsame_q_absurd (foldedCreasePos α ⟨1, by omega⟩) hxm hym)
  · exact ⟨hx0', hx1', hxm, hy1', hy2', hym⟩
  · exact absurd (lt_trans (lt_trans (lt_trans hσ01 hx1') hlt) hy0') (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans hx1' hlt) hy1') (lt_irrefl _)
  · exact False.elim (hsame_q_absurd (foldedCreasePos α ⟨2, by omega⟩) hxm hym)

/-- Gap-1 left locking: if one endpoint `x` of an interior crease `e` with `p 2 < p (keep e)` lies
in the `(σ 0, σ 1)` left sub-gap (bucket `2`), then the other endpoint `x'` also lies in
`(σ 0, σ 1)` with bucket `2`. -/
lemma restack_G1L_lock {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ)
    {e x x' : Fin (2 * (n - 1))} (he0 : e ≠ ⟨0, by omega⟩) (he1 : e ≠ ⟨1, by omega⟩)
    (hxx' : (x = cyclicPred (by omega) e ∧ x' = e) ∨ (x = e ∧ x' = cyclicPred (by omega) e))
    (hgt2 : foldedCreasePos α ⟨2, by omega⟩ < foldedCreasePos α (crimpKeepIdx hn2 e))
    (hx0 : σ ⟨0, by omega⟩ < σ (crimpKeepIdx hn2 x))
    (hx1 : σ (crimpKeepIdx hn2 x) < σ ⟨1, by omega⟩)
    (hxm : max (foldedCreasePos α (crimpKeepIdx hn2 x))
        (foldedCreasePos α (cyclicSucc (by omega) (crimpKeepIdx hn2 x))) ≤
        foldedCreasePos α ⟨1, by omega⟩) :
    σ ⟨0, by omega⟩ < σ (crimpKeepIdx hn2 x') ∧ σ (crimpKeepIdx hn2 x') < σ ⟨1, by omega⟩ ∧
      restackBucket hn2 α σ x' = 2 := by
  let h2n : 0 < 2 * n := by omega
  let i0 : Fin (2 * n) := ⟨0, h2n⟩
  let i1 : Fin (2 * n) := ⟨1, by omega⟩
  let i2 : Fin (2 * n) := ⟨2, by omega⟩
  set p := foldedCreasePos α
  obtain ⟨_, hp02, hp21, _⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hp01 : p i0 < p i1 := lt_of_le_of_lt hp02 hp21
  obtain ⟨hσ01, _⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hpred1 : cyclicPred h2n i1 = i0 := by
    ext; simp [i1, i0, cyclicPred_val, show 1 + 2 * n - 1 = 2 * n by omega]
  have hsucc0 : cyclicSucc h2n i0 = i1 := by
    ext; simp [i0, i1, Nat.mod_eq_of_lt (show 1 < 2 * n by omega)]
  have hsucc1 : cyclicSucc h2n i1 = i2 := by
    ext; simp [i1, i2, cyclicSucc_val, Nat.mod_eq_of_lt (show 2 < 2 * n by omega)]
  have he1' : e.val ≠ 1 := fun h ↦ he1 (Fin.ext h)
  have hx_mem : x = cyclicPred (by omega) e ∨ x = e := by
    rcases hxx' with ⟨h, _⟩ | ⟨h, _⟩; · exact Or.inl h
    · exact Or.inr h
  have hx'_mem : x' = cyclicPred (by omega) e ∨ x' = e := by
    rcases hxx' with ⟨_, h⟩ | ⟨_, h⟩; · exact Or.inr h
    · exact Or.inl h
  have hx0' := restack_ne_zero_of_pair hn2 he0 he1 hx_mem
  have hx'0' := restack_ne_zero_of_pair hn2 he0 he1 hx'_mem
  set ke := crimpKeepIdx hn2 e; set kx := crimpKeepIdx hn2 x; set kx' := crimpKeepIdx hn2 x'
  obtain ⟨_, hle_max_x, hsev_x, _⟩ := restack_endpoint_props hn2 hpos hK e x hx_mem hx0'
  obtain ⟨hmin_x'_le, _, _, hsod_x'⟩ := restack_endpoint_props hn2 hpos hK e x' hx'_mem hx'0'
  have hpe_le1 : p ke ≤ p i1 := le_trans hle_max_x hxm
  have hpred_ke := cyclicPred_crimpKeepIdx_of_ne_one hn2 he1'
  have hbet_ke : ∀ s : Fin (2 * n), (σ kx' < σ s ∧ σ s < σ kx ∨ σ kx < σ s ∧ σ s < σ kx') →
      min (σ (cyclicPred h2n ke)) (σ ke) < σ s ∧
        σ s < max (σ (cyclicPred h2n ke)) (σ ke) := fun s hs ↦ by
    rw [hpred_ke]
    rcases hxx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [min_eq_right (le_of_lt (lt_trans h1 h2)), max_eq_left (le_of_lt (lt_trans h1 h2))]
        exact ⟨h1, h2⟩
      · rw [min_eq_left (le_of_lt (lt_trans h1 h2)), max_eq_right (le_of_lt (lt_trans h1 h2))]
        exact ⟨h1, h2⟩
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [min_eq_left (le_of_lt (lt_trans h1 h2)), max_eq_right (le_of_lt (lt_trans h1 h2))]
        exact ⟨h1, h2⟩
      · rw [min_eq_right (le_of_lt (lt_trans h1 h2)), max_eq_left (le_of_lt (lt_trans h1 h2))]
        exact ⟨h1, h2⟩
  have hcr_ke : ∀ c₁ c₂ : Fin (2 * n), IntervalsCross (σ kx) (σ kx') c₁ c₂ →
      IntervalsCross (σ (cyclicPred h2n ke)) (σ ke) c₁ c₂ := fun c₁ c₂ hc ↦ by
    rw [hpred_ke]; rcases hxx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · exact hc
    · rwa [intervalsCross_comm_left] at hc
  have hkx'_gt0 : σ i0 < σ kx' := by
    rcases lt_or_gt_of_ne (restack_kept_ne_012 hn2 σ hx'0').1 with hlt0 | hgt0
    · exfalso; rcases lt_or_eq_of_le hpe_le1 with hlt1 | heq1
      · exact hσ.no_piercing (i := ke) (j := i0)
          (by rw [hsucc0, min_eq_left (le_of_lt hp01), max_eq_right (le_of_lt hp01)]
              exact ⟨lt_of_le_of_lt hp02 hgt2, hlt1⟩) (hbet_ke i0 (Or.inl ⟨hlt0, hx0⟩))
      · rcases Nat.even_or_odd (ke : ℕ) with he | ho
        · exact not_lt.mpr (le_trans hxm (le_of_eq heq1.symm)) (hsev_x he)
        · exact hσ.no_crossing (i := ke) (j := i1) (ho.add_odd (by decide : Odd 1)) heq1
            (by rw [hpred1]; exact hcr_ke _ _ (by
              rw [intervalsCross_iff, min_eq_right (le_of_lt (lt_trans hlt0 hx0)),
                max_eq_left (le_of_lt (lt_trans hlt0 hx0)),
                min_eq_left (le_of_lt hσ01), max_eq_right (le_of_lt hσ01)]
              exact Or.inl ⟨hlt0, hx0, hx1⟩))
    · exact hgt0
  have hkx'_lt1 : σ kx' < σ i1 := by
    rcases lt_or_gt_of_ne (restack_kept_ne_012 hn2 σ hx'0').2.1 with hlt1 | hgt1
    · exact hlt1
    · exfalso; rcases lt_or_eq_of_le hpe_le1 with hpe_lt1 | heq1
      · exact hσ.no_piercing (i := ke) (j := i1)
          (by rw [hsucc1, min_eq_right (le_of_lt hp21), max_eq_left (le_of_lt hp21)]
              exact ⟨hgt2, hpe_lt1⟩) (hbet_ke i1 (Or.inr ⟨hx1, hgt1⟩))
      · rcases Nat.even_or_odd (ke : ℕ) with he | ho
        · exact not_lt.mpr (le_trans hxm (le_of_eq heq1.symm)) (hsev_x he)
        · exact hσ.no_crossing (i := ke) (j := i1) (ho.add_odd (by decide : Odd 1)) heq1
            (by rw [hpred1]; exact hcr_ke _ _ (by
              rw [intervalsCross_iff, min_eq_left (le_of_lt (lt_trans hx1 hgt1)),
                max_eq_right (le_of_lt (lt_trans hx1 hgt1)),
                min_eq_left (le_of_lt hσ01), max_eq_right (le_of_lt hσ01)]
              exact Or.inr ⟨hx0, hx1, hgt1⟩))
  have hbx' : restackBucket hn2 α σ x' = 2 := by
    rcases restackBucket_ne_one hn2 α σ hx'0' with h0 | h2
    · exfalso
      rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hx'0' h0 with h | ⟨_, _, hge1⟩ | ⟨h, _, _⟩
      · exact lt_irrefl _ (lt_trans hkx'_gt0 h)
      · rcases lt_or_eq_of_le hpe_le1 with hlt1 | heq1
        · exact lt_irrefl _ (lt_of_le_of_lt (le_trans hge1 hmin_x'_le) hlt1)
        · rcases Nat.even_or_odd (ke : ℕ) with he | ho
          · exact not_lt.mpr (le_trans hxm (le_of_eq heq1.symm)) (hsev_x he)
          · exact lt_irrefl _ (lt_of_le_of_lt (le_trans (le_of_eq heq1) hge1) (hsod_x' ho))
      · exact lt_irrefl _ (lt_trans hkx'_lt1 h)
    · exact h2
  exact ⟨hkx'_gt0, hkx'_lt1, hbx'⟩

/-- Gap-2 right locking: if one endpoint `y` of an interior crease `e` with `p (keep e) < p 1` lies
in the `(σ 1, σ 2)` right sub-gap (bucket `0`), then the other endpoint `y'` also lies in
`(σ 1, σ 2)` with bucket `0`. -/
lemma restack_G2R_lock {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ)
    {e y y' : Fin (2 * (n - 1))} (he0 : e ≠ ⟨0, by omega⟩) (he1 : e ≠ ⟨1, by omega⟩)
    (hyy' : (y = cyclicPred (by omega) e ∧ y' = e) ∨ (y = e ∧ y' = cyclicPred (by omega) e))
    (hlt1 : foldedCreasePos α (crimpKeepIdx hn2 e) < foldedCreasePos α ⟨1, by omega⟩)
    (hy1 : σ ⟨1, by omega⟩ < σ (crimpKeepIdx hn2 y))
    (hy2 : σ (crimpKeepIdx hn2 y) < σ ⟨2, by omega⟩)
    (hym : foldedCreasePos α ⟨2, by omega⟩ ≤
        min (foldedCreasePos α (crimpKeepIdx hn2 y))
          (foldedCreasePos α (cyclicSucc (by omega) (crimpKeepIdx hn2 y)))) :
    σ ⟨1, by omega⟩ < σ (crimpKeepIdx hn2 y') ∧ σ (crimpKeepIdx hn2 y') < σ ⟨2, by omega⟩ ∧
      restackBucket hn2 α σ y' = 0 := by
  let h2n : 0 < 2 * n := by omega
  let i1 : Fin (2 * n) := ⟨1, by omega⟩
  let i2 : Fin (2 * n) := ⟨2, by omega⟩
  let i3 : Fin (2 * n) := ⟨3, by omega⟩
  set p := foldedCreasePos α
  obtain ⟨_, _, hp21, hp13⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hp23 : p i2 < p i3 := lt_of_lt_of_le hp21 hp13
  obtain ⟨_, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hpred2 : cyclicPred h2n i2 = i1 := by
    ext; simp only [i2, i1, cyclicPred_val]
    rw [show 2 + 2 * n - 1 = 1 + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsucc1 : cyclicSucc h2n i1 = i2 := by
    ext; simp [i1, i2, cyclicSucc_val, Nat.mod_eq_of_lt (show 2 < 2 * n by omega)]
  have hsucc2 : cyclicSucc h2n i2 = i3 := by
    ext; simp [i2, i3, cyclicSucc_val, Nat.mod_eq_of_lt (show 3 < 2 * n by omega)]
  have he1' : e.val ≠ 1 := fun h ↦ he1 (Fin.ext h)
  have hy_mem : y = cyclicPred (by omega) e ∨ y = e := by
    rcases hyy' with ⟨h, _⟩ | ⟨h, _⟩; · exact Or.inl h
    · exact Or.inr h
  have hy'_mem : y' = cyclicPred (by omega) e ∨ y' = e := by
    rcases hyy' with ⟨_, h⟩ | ⟨_, h⟩; · exact Or.inr h
    · exact Or.inl h
  have hy0' := restack_ne_zero_of_pair hn2 he0 he1 hy_mem
  have hy'0' := restack_ne_zero_of_pair hn2 he0 he1 hy'_mem
  set ke := crimpKeepIdx hn2 e; set ky := crimpKeepIdx hn2 y; set ky' := crimpKeepIdx hn2 y'
  obtain ⟨hmin_y_le, _, _, hsod_y⟩ := restack_endpoint_props hn2 hpos hK e y hy_mem hy0'
  obtain ⟨_, hle_max_y', hsev_y', _⟩ := restack_endpoint_props hn2 hpos hK e y' hy'_mem hy'0'
  have hpe_ge2 : p i2 ≤ p ke := le_trans hym hmin_y_le
  have hpred_ke := cyclicPred_crimpKeepIdx_of_ne_one hn2 he1'
  have hbet_ke : ∀ s : Fin (2 * n), (σ ky' < σ s ∧ σ s < σ ky ∨ σ ky < σ s ∧ σ s < σ ky') →
      min (σ (cyclicPred h2n ke)) (σ ke) < σ s ∧
        σ s < max (σ (cyclicPred h2n ke)) (σ ke) := fun s hs ↦ by
    rw [hpred_ke]
    rcases hyy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [min_eq_right (le_of_lt (lt_trans h1 h2)), max_eq_left (le_of_lt (lt_trans h1 h2))]
        exact ⟨h1, h2⟩
      · rw [min_eq_left (le_of_lt (lt_trans h1 h2)), max_eq_right (le_of_lt (lt_trans h1 h2))]
        exact ⟨h1, h2⟩
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [min_eq_left (le_of_lt (lt_trans h1 h2)), max_eq_right (le_of_lt (lt_trans h1 h2))]
        exact ⟨h1, h2⟩
      · rw [min_eq_right (le_of_lt (lt_trans h1 h2)), max_eq_left (le_of_lt (lt_trans h1 h2))]
        exact ⟨h1, h2⟩
  have hcr_ke : ∀ c₁ c₂ : Fin (2 * n), IntervalsCross (σ ky) (σ ky') c₁ c₂ →
      IntervalsCross (σ (cyclicPred h2n ke)) (σ ke) c₁ c₂ := fun c₁ c₂ hc ↦ by
    rw [hpred_ke]; rcases hyy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · exact hc
    · rwa [intervalsCross_comm_left] at hc
  have hky'_gt1 : σ i1 < σ ky' := by
    rcases lt_or_gt_of_ne (restack_kept_ne_012 hn2 σ hy'0').2.1 with hlt1' | hgt1'
    · exfalso; rcases lt_or_eq_of_le hpe_ge2 with hgt2 | heq2
      · exact hσ.no_piercing (i := ke) (j := i1)
          (by rw [hsucc1, min_eq_right (le_of_lt hp21), max_eq_left (le_of_lt hp21)]
              exact ⟨hgt2, hlt1⟩) (hbet_ke i1 (Or.inl ⟨hlt1', hy1⟩))
      · rcases Nat.even_or_odd (ke : ℕ) with he | ho
        · exact hσ.no_crossing (i := ke) (j := i2) (he.add (by decide : Even 2)) heq2.symm
            (by rw [hpred2]; exact hcr_ke _ _ (by
              rw [intervalsCross_iff, min_eq_right (le_of_lt (lt_trans hlt1' hy1)),
                max_eq_left (le_of_lt (lt_trans hlt1' hy1)),
                min_eq_left (le_of_lt hσ12), max_eq_right (le_of_lt hσ12)]
              exact Or.inl ⟨hlt1', hy1, hy2⟩))
        · exact not_lt.mpr (le_trans (le_of_eq heq2.symm) hym) (hsod_y ho)
    · exact hgt1'
  have hky'_lt2 : σ ky' < σ i2 := by
    rcases lt_or_gt_of_ne (restack_kept_ne_012 hn2 σ hy'0').2.2 with hlt2' | hgt2'
    · exact hlt2'
    · exfalso; rcases lt_or_eq_of_le hpe_ge2 with hgt2 | heq2
      · exact hσ.no_piercing (i := ke) (j := i2)
          (by rw [hsucc2, min_eq_left (le_of_lt hp23), max_eq_right (le_of_lt hp23)]
              exact ⟨hgt2, lt_of_lt_of_le hlt1 hp13⟩) (hbet_ke i2 (Or.inr ⟨hy2, hgt2'⟩))
      · rcases Nat.even_or_odd (ke : ℕ) with he | ho
        · exact hσ.no_crossing (i := ke) (j := i2) (he.add (by decide : Even 2)) heq2.symm
            (by rw [hpred2]; exact hcr_ke _ _ (by
              rw [intervalsCross_iff, min_eq_left (le_of_lt (lt_trans hy2 hgt2')),
                max_eq_right (le_of_lt (lt_trans hy2 hgt2')),
                min_eq_left (le_of_lt hσ12), max_eq_right (le_of_lt hσ12)]
              exact Or.inr ⟨hy1, hy2, hgt2'⟩))
        · exact not_lt.mpr (le_trans (le_of_eq heq2.symm) hym) (hsod_y ho)
  have hby' : restackBucket hn2 α σ y' = 0 := by
    rcases restackBucket_ne_one hn2 α σ hy'0' with h0 | h2; · exact h0
    · exfalso; rcases restackBucket_eq_two_elim hn2 hy'0' h2 with h | ⟨_, h, _⟩ | ⟨_, _, hle2⟩
      · exact lt_irrefl _ (lt_trans hky'_lt2 h)
      · exact lt_irrefl _ (lt_trans hky'_gt1 h)
      · rcases lt_or_eq_of_le hpe_ge2 with hgt2 | heq2
        · exact lt_irrefl _ (lt_of_lt_of_le hgt2 (le_trans hle_max_y' hle2))
        · rcases Nat.even_or_odd (ke : ℕ) with he | ho
          · exact lt_irrefl _ (lt_of_lt_of_le (hsev_y' he) (le_trans hle2 (le_of_eq heq2)))
          · exact not_lt.mpr (le_trans (le_of_eq heq2.symm) hym) (hsod_y ho)
  exact ⟨hky'_gt1, hky'_lt2, hby'⟩

/-- No interior kept crease can have its lower endpoint in bucket `2` and upper endpoint in
bucket `0`. -/
lemma restack_no_two_to_zero_crease {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ)
    {c x y : Fin (2 * (n - 1))} (hc0 : c ≠ ⟨0, by omega⟩) (hc1 : c ≠ ⟨1, by omega⟩)
    (hxy : (x = cyclicPred (by omega) c ∧ y = c) ∨ (x = c ∧ y = cyclicPred (by omega) c))
    (hlt : σ (crimpKeepIdx hn2 x) < σ (crimpKeepIdx hn2 y))
    (hbx : restackBucket hn2 α σ x = 2) (hby : restackBucket hn2 α σ y = 0) : False := by
  obtain ⟨_, _, hp21, _⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hx_mem : x = cyclicPred (by omega) c ∨ x = c := by
    rcases hxy with ⟨h, _⟩ | ⟨h, _⟩; · exact Or.inl h
    · exact Or.inr h
  have hy_mem : y = cyclicPred (by omega) c ∨ y = c := by
    rcases hxy with ⟨_, h⟩ | ⟨_, h⟩; · exact Or.inr h
    · exact Or.inl h
  have hx0 := restack_ne_zero_of_pair hn2 hc0 hc1 hx_mem
  have hy0 := restack_ne_zero_of_pair hn2 hc0 hc1 hy_mem
  obtain ⟨hx0', hx1', hxm, hy1', hy2', hym⟩ :=
    restack_pair_two_zero hn2 hpos hK hf1 hf2 hσ hx_mem hy_mem hx0 hy0
      ⟨_, rfl⟩ rfl hbx hby hlt
  obtain ⟨hmin_y, _, _, _⟩ := restack_endpoint_props hn2 hpos hK c y hy_mem hy0
  rcases lt_or_eq_of_le (le_trans hym hmin_y) with hgt2 | heq2
  · have ⟨_, _, hby2⟩ := restack_G1L_lock hn2 hpos hK hmin hf1 hf2 hσ hc0 hc1 hxy hgt2 hx0' hx1' hxm
    exact absurd (hby.symm.trans hby2) (by decide)
  · have hxy_rev : (y = cyclicPred (by omega) c ∧ x = c) ∨ (y = c ∧ x = cyclicPred (by omega) c) :=
      by rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩; · exact Or.inr ⟨h2, h1⟩
         · exact Or.inl ⟨h2, h1⟩
    have ⟨_, _, hbx0⟩ := restack_G2R_lock hn2 hpos hK hmin hf1 hf2 hσ hc0 hc1 hxy_rev
      (heq2 ▸ hp21) hy1' hy2' hym
    exact absurd (hbx.symm.trans hbx0) (by decide)

/-- The last kept sector `ulast = 2 * (n - 1) - 1` lies in bucket `0` iff it sits below sector `0`
in `σ`. -/
lemma restackBucket_ulast_iff {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) :
    restackBucket hn2 α σ ⟨2 * (n - 1) - 1, by omega⟩ = 0 ↔
      σ (crimpKeepIdx hn2 ⟨2 * (n - 1) - 1, by omega⟩) < σ ⟨0, by omega⟩ := by
  let h2n : 0 < 2 * n := by omega
  let ulast : Fin (2 * (n - 1)) := ⟨2 * (n - 1) - 1, by omega⟩
  let i0 : Fin (2 * n) := ⟨0, h2n⟩
  let i1 : Fin (2 * n) := ⟨1, by omega⟩
  let i2 : Fin (2 * n) := ⟨2, by omega⟩
  set p := foldedCreasePos α
  obtain ⟨_, hp02, hp21, _⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hp01 : p i0 < p i1 := lt_of_le_of_lt hp02 hp21
  obtain ⟨hσ01, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hσ02 : σ i0 < σ i2 := lt_trans hσ01 hσ12
  have hpred2 : cyclicPred h2n i2 = i1 := by
    ext; simp only [i2, i1, cyclicPred_val]
    rw [show 2 + 2 * n - 1 = 1 + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hul0 : ulast.val ≠ 0 := by dsimp [ulast]; omega
  have hkl : crimpKeepIdx hn2 ulast = ⟨2 * n - 1, by omega⟩ := by
    ext; simp [crimpKeepIdx_val, hul0, ulast]; omega
  have hsucc_kl : cyclicSucc h2n (crimpKeepIdx hn2 ulast) = i0 := by
    rw [hkl]; ext; simp [i0]
  have hmin_le : min (p (crimpKeepIdx hn2 ulast)) (p (cyclicSucc h2n (crimpKeepIdx hn2 ulast))) ≤
      p i0 := by rw [hsucc_kl]; exact min_le_right _ _
  change restackBucket hn2 α σ ulast = 0 ↔ σ (crimpKeepIdx hn2 ulast) < σ i0
  rcases restackBucket_ne_one hn2 α σ hul0 with h0 | h2
  · simp only [h0, true_iff]
    rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hul0 h0 with
        hlt | ⟨_, _, hge1⟩ | ⟨hgt1, hlt2, hge2⟩
    · exact hlt
    · exact absurd (lt_of_lt_of_le hp01 (le_trans hge1 hmin_le)) (lt_irrefl _)
    · exfalso
      have hp02_eq : p i0 = p i2 := le_antisymm hp02 (le_trans hge2 hmin_le)
      have hpred_i0 : cyclicPred h2n i0 = crimpKeepIdx hn2 ulast := by
        rw [← hsucc_kl, cyclicPred_cyclicSucc]
      have hlt0 := lt_trans hσ01 hgt1
      exact hσ.no_crossing (i := i0) (j := i2) (by simp [i0, i2]) hp02_eq (by
        rw [hpred_i0, hpred2, intervalsCross_iff, min_eq_right (le_of_lt hlt0),
          max_eq_left (le_of_lt hlt0), min_eq_left (le_of_lt hσ12), max_eq_right (le_of_lt hσ12)]
        exact Or.inl ⟨hσ01, hgt1, hlt2⟩)
  · simp only [h2, show (2 : Fin 3) ≠ 0 by decide, false_iff, not_lt]
    rcases restackBucket_eq_two_elim hn2 hul0 h2 with hgt2 | ⟨hgt0, _, _⟩ | ⟨hgt1, _, _⟩
    · exact le_of_lt (lt_trans hσ02 hgt2)
    · exact le_of_lt hgt0
    · exact le_of_lt (lt_trans hσ01 hgt1)

/-- Kept sector `1` (`crimpKeepIdx 1 = 3`) lies in bucket `2` iff it sits above sector `2` in
`σ`. -/
lemma restackBucket_u1_iff {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) :
    restackBucket hn2 α σ ⟨1, by omega⟩ = 2 ↔ σ ⟨2, by omega⟩ < σ ⟨3, by omega⟩ := by
  let h2n : 0 < 2 * n := by omega
  let u1 : Fin (2 * (n - 1)) := ⟨1, by omega⟩
  let i0 : Fin (2 * n) := ⟨0, h2n⟩
  let i1 : Fin (2 * n) := ⟨1, by omega⟩
  let i2 : Fin (2 * n) := ⟨2, by omega⟩
  let i3 : Fin (2 * n) := ⟨3, by omega⟩
  set p := foldedCreasePos α
  obtain ⟨_, _, hp21, hp13⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hp23 : p i2 < p i3 := lt_of_lt_of_le hp21 hp13
  obtain ⟨hσ01, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hσ02 : σ i0 < σ i2 := lt_trans hσ01 hσ12
  have hpred1 : cyclicPred h2n i1 = i0 := by
    ext; simp [i1, i0, cyclicPred_val, show 1 + 2 * n - 1 = 2 * n by omega]
  have hpred3 : cyclicPred h2n i3 = i2 := by
    ext; simp only [i3, i2, cyclicPred_val]
    rw [show 3 + 2 * n - 1 = 2 + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hkeep1 : crimpKeepIdx hn2 u1 = i3 := by ext; simp [u1, i3]
  have hu1_ne0 : u1.val ≠ 0 := by simp [u1]
  have hmax_ge : p i3 ≤ max (p (crimpKeepIdx hn2 u1)) (p (cyclicSucc h2n (crimpKeepIdx hn2 u1))) :=
    by rw [hkeep1]; exact le_max_left _ _
  change restackBucket hn2 α σ u1 = 2 ↔ σ i2 < σ i3
  rcases restackBucket_ne_one hn2 α σ hu1_ne0 with h0 | h2
  · simp only [h0, show (0 : Fin 3) ≠ 2 by decide, false_iff, not_lt]
    rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hu1_ne0 h0 with
        hlt0 | ⟨_, hlt1, _⟩ | ⟨_, hlt2, _⟩
    · rw [hkeep1] at hlt0; exact le_of_lt (lt_trans hlt0 hσ02)
    · rw [hkeep1] at hlt1; exact le_of_lt (lt_trans hlt1 hσ12)
    · rw [hkeep1] at hlt2; exact le_of_lt hlt2
  · simp only [h2, true_iff]
    rcases restackBucket_eq_two_elim hn2 hu1_ne0 h2 with hgt2 | ⟨hgt0, hlt1, hle1⟩ | ⟨_, _, hle2⟩
    · rwa [hkeep1] at hgt2
    · exfalso; rw [hkeep1] at hgt0 hlt1
      have hp13_eq : p i1 = p i3 := le_antisymm hp13 (le_trans hmax_ge hle1)
      have hlt2 := lt_trans hlt1 hσ12
      exact hσ.no_crossing (i := i1) (j := i3) (by change Even (1 + 3); decide) hp13_eq (by
        rw [hpred1, hpred3, intervalsCross_iff, min_eq_left (le_of_lt hσ01),
          max_eq_right (le_of_lt hσ01), min_eq_right (le_of_lt hlt2), max_eq_left (le_of_lt hlt2)]
        exact Or.inl ⟨hgt0, hlt1, hσ12⟩)
    · exact absurd (lt_of_lt_of_le hp23 (le_trans hmax_ge hle2)) (lt_irrefl _)

/-- The lexicographic restacking key preserves the relative layer order across every kept crease. -/
lemma restackKey_crease_lt_iff {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) (e : Fin (2 * (n - 1))) :
    restackKey hn2 α σ (cyclicPred (by omega) e) < restackKey hn2 α σ e ↔
      σ (cyclicPred (by omega) (crimpKeepIdx hn2 e)) < σ (crimpKeepIdx hn2 e) := by
  let h2n : 0 < 2 * n := by omega
  let h2n' : 0 < 2 * (n - 1) := by omega
  let u0 : Fin (2 * (n - 1)) := ⟨0, h2n'⟩
  let u1 : Fin (2 * (n - 1)) := ⟨1, by omega⟩
  let ulast : Fin (2 * (n - 1)) := ⟨2 * (n - 1) - 1, by omega⟩
  have hpred0' : cyclicPred h2n' u0 = ulast := by ext; simp [u0, ulast]
  have hpred1' : cyclicPred h2n' u1 = u0 := by
    ext; simp [u1, u0, cyclicPred_val, show 1 + 2 * (n - 1) - 1 = 2 * (n - 1) by omega]
  have hpred3 : cyclicPred h2n ⟨3, by omega⟩ = ⟨2, by omega⟩ := by
    ext; simp only [cyclicPred_val]
    rw [show 3 + 2 * n - 1 = 2 + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hkeep0 : crimpKeepIdx hn2 u0 = ⟨0, h2n⟩ := rfl
  have hkeep1 : crimpKeepIdx hn2 u1 = ⟨3, by omega⟩ := by ext; simp [u1]
  have hb_u0 := restackBucket_zero hn2 α σ
  have hb_last := restackBucket_ulast_iff hn2 hpos hmin hf1 hf2 hσ
  have hb_u1 := restackBucket_u1_iff hn2 hpos hmin hf1 hf2 hσ
  rw [restackKey_lt_iff]
  by_cases he0 : e.val = 0
  · have he : e = u0 := Fin.ext he0
    have hpred_i0 : cyclicPred h2n ⟨0, h2n⟩ = crimpKeepIdx hn2 ulast := by
      ext; simp [crimpKeepIdx_val, ulast, show 2 * (n - 1) - 1 ≠ 0 by omega]; omega
    rw [he, hpred0', hkeep0, hpred_i0, hb_u0, ← hb_last]
    rcases restackBucket_ne_one hn2 α σ (by dsimp [ulast]; omega : ulast.val ≠ 0) with h0 | h2
    · simp only [h0, show (0 : Fin 3) < 1 by decide, true_or, true_iff]; exact h0
    · simp only [h2, show ¬ (2 : Fin 3) < 1 by decide, show (2 : Fin 3) ≠ 1 by decide, false_and,
        or_self, false_iff]; change ¬ restackBucket hn2 α σ ulast = 0; simp [h2]
  · by_cases he1 : e.val = 1
    · have he : e = u1 := Fin.ext he1
      rw [he, hpred1', hkeep1, hpred3, hb_u0, ← hb_u1]
      rcases restackBucket_ne_one hn2 α σ (by simp [u1] : u1.val ≠ 0) with h0 | h2
      · simp only [h0, show ¬ (1 : Fin 3) < 0 by decide, show (1 : Fin 3) ≠ 0 by decide, false_and,
          or_self, false_iff]; change ¬ restackBucket hn2 α σ u1 = 2; simp [h0]
      · simp only [h2, show (1 : Fin 3) < 2 by decide, true_or, true_iff]; exact h2
    · have hpu0 := cyclicPred_ne_zero_of_ne h2n' he0 he1
      rw [cyclicPred_crimpKeepIdx_of_ne_one hn2 he1]
      have hne_σ : σ (crimpKeepIdx hn2 (cyclicPred h2n' e)) ≠ σ (crimpKeepIdx hn2 e) := fun h ↦
        cyclicPred_ne_self_of_two_le (by omega) e (crimpKeepIdx_injective hn2 (σ.injective h))
      rcases restackBucket_ne_one hn2 α σ hpu0 with hbu | hbu <;>
        rcases restackBucket_ne_one hn2 α σ he0 with hbe | hbe
      · rw [hbu, hbe]; simp
      · rw [hbu, hbe]
        have hlt : σ (crimpKeepIdx hn2 (cyclicPred h2n' e)) < σ (crimpKeepIdx hn2 e) :=
          (lt_or_gt_of_ne hne_σ).resolve_right fun hgt ↦
            restack_no_two_to_zero_crease hn2 hpos hK hmin hf1 hf2 hσ
              (fun h ↦ he0 (congrArg Fin.val h)) (fun h ↦ he1 (congrArg Fin.val h))
              (Or.inr ⟨rfl, rfl⟩) hgt hbe hbu
        simp [hlt, show (0 : Fin 3) < 2 by decide]
      · rw [hbu, hbe]
        have hnot : ¬ σ (crimpKeepIdx hn2 (cyclicPred h2n' e)) < σ (crimpKeepIdx hn2 e) :=
          fun hlt ↦ restack_no_two_to_zero_crease hn2 hpos hK hmin hf1 hf2 hσ
            (fun h ↦ he0 (congrArg Fin.val h)) (fun h ↦ he1 (congrArg Fin.val h))
            (Or.inl ⟨rfl, rfl⟩) hlt hbu hbe
        simp [hnot, show ¬ (2 : Fin 3) < 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
      · rw [hbu, hbe]; simp

/-- If `x₁, x₂` are the two endpoints of kept crease `e` ordered by `restackKey`, then their
corresponding original sectors `restackSecOf hn2 e x₁` and `restackSecOf hn2 e x₂` are ordered the
same way by `σ`. -/
lemma restack_sigma_lt_of_pair {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ)
    {e x₁ x₂ : Fin (2 * (n - 1))}
    (hp : (x₁ = cyclicPred (by omega) e ∧ x₂ = e) ∨ (x₁ = e ∧ x₂ = cyclicPred (by omega) e))
    (hlt : restackKey hn2 α σ x₁ < restackKey hn2 α σ x₂) :
    σ (restackSecOf hn2 e x₁) < σ (restackSecOf hn2 e x₂) := by
  have hiff := restackKey_crease_lt_iff hn2 hpos hK hmin hf1 hf2 hσ
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [restackSecOf_pred, restackSecOf_self]; exact (hiff x₂).mp hlt
  · rw [restackSecOf_self, restackSecOf_pred]
    have hnot : ¬ σ (cyclicPred (by omega) (crimpKeepIdx hn2 x₁)) < σ (crimpKeepIdx hn2 x₁) :=
      fun h ↦ lt_irrefl _ (lt_trans hlt ((hiff x₁).mpr h))
    have hne : σ (crimpKeepIdx hn2 x₁) ≠ σ (cyclicPred (by omega) (crimpKeepIdx hn2 x₁)) :=
      fun h ↦ cyclicPred_ne_self_of_two_le (by omega) (crimpKeepIdx hn2 x₁) (σ.injective h.symm)
    exact lt_of_le_of_ne (not_lt.mp hnot) hne

end RestackOrdered

end PaperLib.OrigamiFlatFold
