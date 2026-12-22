module

public import PaperLib.Combinatorics.DifferenceSet.HyperplaneConstruction
public import Mathlib.Data.ZMod.Basic

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Higher-Dimensional Singer Difference Sets and Projective Hyperplane Families

This module extends the hyperplane-family framework of
`PaperLib.Combinatorics.DifferenceSet.HyperplaneConstruction` with triple-hyperplane
intersection cardinalities and Singer's higher-dimensional projective construction over finite
fields:

1. **Triple hyperplane intersections (`IsHyperplaneFamily.card_inf_inf_eq_or`)**:
   for any `(q, s)`-hyperplane family `H : ι → Submodule F V` with `2 ≤ s` and distinct indices
   `i ≠ j`, the intersection `H i ⊓ H j ⊓ H r` with any third hyperplane `H r` has cardinality
   either `q ^ (s - 1)` (when `H i ⊓ H j ≤ H r`) or `q ^ (s - 2)` (when `¬ (H i ⊓ H j ≤ H r)`).
2. **Higher-dimensional Singer difference sets (`exists_isDifferenceSet_singer_dim_prime_pow`)**:
   for every prime power `q = p ^ k` (`p` prime, `1 ≤ k`) and every projective dimension `1 ≤ n`,
   setting `v = (q ^ (n + 1) - 1) / (q - 1)`, `k₀ = (q ^ n - 1) / (q - 1)`, and
   `l = (q ^ (n - 1) - 1) / (q - 1)`, the multiplicative action of `GF(q ^ (n + 1))ˣ` on a
   hyperplane `H₀ = ker f` yields a `(v, k₀, l)`-difference set `D : Finset (ZMod v)` together
   with a cyclic `(q, n)`-hyperplane family `H : ZMod v → Submodule F V` and injective point map
   `π : ZMod v → V` (`π j ≠ 0`) satisfying `π j ∈ H i ↔ j - i ∈ D`.
3. **Projective `3`-space witness (`isDifferenceSet_pg_three_two`)**:
   `{0, 1, 2, 7, 9, 12, 13} : Finset (ZMod 15)` is a `(15, 7, 3)`-difference set realizing
   `PG(3, 2)`.

## Main declarations

- `Finset.IsHyperplaneFamily.card_inf_inf_eq_or`: cardinality dichotomy `q ^ (s - 1)` vs
  `q ^ (s - 2)` for triple hyperplane intersections.
- `Finset.exists_isDifferenceSet_singer_dim_prime_pow`,
  `Finset.exists_isDifferenceSet_singer_dim`: existence of cyclic `(q, n)`-hyperplane families
  and `(v, k₀, l)`-difference sets for every prime power `q` and `1 ≤ n`.
- `Finset.singerDimDifferenceSet`, `Finset.singerDimDifferenceSet_def`,
  `Finset.isDifferenceSet_singerDimDifferenceSet`, `Finset.card_singerDimDifferenceSet`: chosen
  higher-dimensional Singer difference set and its parameter theorems.
- `Finset.isDifferenceSet_pg_three_two`: `(15, 7, 3)`-difference set witness in `ZMod 15`.

## References

* Yifeng Xiong, Junsheng Mu, Shuangyang Li, Marco Lops, Jianhua Zhang, *Masked Modulation:
  High-Throughput Half-Duplex ISAC Transmission Waveform Design*, arXiv:2502.08996 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Finset

section TripleIntersection

variable {F V ι : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Module.Finite F V] [Fintype ι]

/-- In any `(q, s)`-hyperplane family `H` with `2 ≤ s`, for distinct `i ≠ j` and any third index
`r`, the triple intersection `H i ⊓ H j ⊓ H r` has cardinality `q ^ (s - 1)` if `H i ⊓ H j ≤ H r`
and `q ^ (s - 2)` otherwise. -/
theorem IsHyperplaneFamily.card_inf_inf_eq_or {q s : ℕ} {H : ι → Submodule F V}
    (h : IsHyperplaneFamily q s H) (hs : 2 ≤ s) {i j : ι} (hij : i ≠ j) (r : ι) :
    Nat.card (H i ⊓ H j ⊓ H r : Submodule F V) = q ^ (s - 1) ∨
      Nat.card (H i ⊓ H j ⊓ H r : Submodule F V) = q ^ (s - 2) := by
  by_cases hle : H i ⊓ H j ≤ H r
  · left
    have hinf : H i ⊓ H j ⊓ H r = H i ⊓ H j := inf_of_le_left hle
    rw [hinf]
    exact h.card_inf_eq hij
  · right
    classical
    let _ : Finite V := Module.finite_of_finite F
    let _ : Fintype (H i ⊓ H j ⊓ H r : Submodule F V) := Fintype.ofFinite _
    have hlt : H r < (H i ⊓ H j) ⊔ H r := by
      refine lt_of_le_of_ne le_sup_right fun heq ↦ hle ?_
      exact heq ▸ le_sup_left
    have hsup_gt : Module.finrank F (H r) <
        Module.finrank F ((H i ⊓ H j) ⊔ H r : Submodule F V) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hsup_le : Module.finrank F ((H i ⊓ H j) ⊔ H r : Submodule F V) ≤
        Module.finrank F V :=
      Submodule.finrank_le _
    have hsup_eq : Module.finrank F ((H i ⊓ H j) ⊔ H r : Submodule F V) = s + 1 := by
      rw [h.finrank_hyperplane r] at hsup_gt
      rw [h.finrank_space] at hsup_le
      omega
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (H i ⊓ H j) (H r)
    rw [hsup_eq, h.finrank_inf_eq hij, h.finrank_hyperplane r] at hgrass
    have hfin_inf : Module.finrank F (H i ⊓ H j ⊓ H r : Submodule F V) = s - 2 := by omega
    have hcard := Module.card_eq_pow_finrank (K := F) (V := (H i ⊓ H j ⊓ H r : Submodule F V))
    rw [Nat.card_eq_fintype_card, hcard, h.card_field, hfin_inf]

end TripleIntersection

section SingerHigherDim

private lemma nat_sub_one_dvd_pow_sub_one (q n : ℕ) : q - 1 ∣ q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
      have hpow : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq1
      have hsplit : q ^ (n + 1) - 1 = q * (q ^ n - 1) + (q - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
        have hle : q ≤ q * q ^ n := Nat.le_mul_of_pos_right q hpow
        omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right ih q) dvd_rfl

private def fixedSubfield (p k : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p] :
    Subfield L where
  carrier := {x : L | x ^ (p ^ k) = x}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [add_pow_char_pow, ha, hb]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact zero_pow (pow_pos (Fact.out : p.Prime).pos k).ne'
  neg_mem' {a} ha := by
    have h0 : (a + -a) ^ (p ^ k) = 0 := by
      rw [add_neg_cancel, zero_pow (pow_pos (Fact.out : p.Prime).pos k).ne']
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [add_pow_char_pow, ha] at h0
    exact eq_neg_of_add_eq_zero_right h0
  inv_mem' {a} ha := by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inv_pow, ha]

private lemma mem_fixedSubfield_iff (p k : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    {x : L} : x ∈ fixedSubfield p k ↔ x ^ (p ^ k) = x := Iff.rfl

private lemma pow_mem_fixedSubfield_iff_dvd (p k : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [CharP L p] {v : ℕ} (hk : 0 < k) {g : Lˣ} (hord : orderOf g = (p ^ k - 1) * v) (r : ℕ) :
    ((g ^ r : Lˣ) : L) ∈ fixedSubfield p k ↔ v ∣ r := by
  have hp : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne'
  have hq1 : p ^ k - 1 ≠ 0 := by omega
  have hrq : r * p ^ k = r + r * (p ^ k - 1) := by
    calc
      r * p ^ k = r * (1 + (p ^ k - 1)) := by congr 1; omega
      _ = r + r * (p ^ k - 1) := by ring
  rw [mem_fixedSubfield_iff, ← Units.val_pow_eq_pow_val, ← pow_mul, hrq, pow_add, ← Units.ext_iff,
    mul_eq_left, ← orderOf_dvd_iff_pow_eq_one, hord, mul_comm (p ^ k - 1) v]
  exact mul_dvd_mul_iff_right hq1

private lemma exists_pow_lt_of_orderOf {L : Type*} [Field L] [Fintype L] {m : ℕ} {g : Lˣ}
    (hord : orderOf g = m) (hcard : Fintype.card L = m + 1) (u : Lˣ) :
    ∃ r < m, g ^ r = u := by
  classical
  have hinj : Set.InjOn (fun r : ℕ ↦ g ^ r) (range m : Set ℕ) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    rw [mem_coe, mem_range, ← hord] at hr₁ hr₂
    exact pow_injOn_Iio_orderOf hr₁ hr₂ h
  have himg : (range m).image (fun r : ℕ ↦ g ^ r) = univ :=
    eq_univ_of_card _ <| by
      rw [card_image_of_injOn hinj, card_range, Fintype.card_units, hcard, Nat.add_sub_cancel]
  rcases mem_image.mp (himg ▸ mem_univ u) with ⟨r, hr, rfl⟩
  exact ⟨r, mem_range.mp hr, rfl⟩

private lemma card_fixedSubfield (p k : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Fintype L]
    [CharP L p] {v : ℕ} (hk : 0 < k) {g : Lˣ} (hord : orderOf g = (p ^ k - 1) * v)
    (hcard : Fintype.card L = (p ^ k - 1) * v + 1) :
    Nat.card (fixedSubfield (L := L) p k) = p ^ k := by
  classical
  have hp : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne'
  have hv_pos : 0 < v := Nat.pos_of_mul_pos_left (hord ▸ orderOf_pos g)
  let K := fixedSubfield (L := L) p k
  let _ : Fintype K := Fintype.ofFinite K
  have hinj : Set.InjOn (fun j : ℕ ↦ ((g ^ (j * v) : Lˣ) : L)) (range (p ^ k - 1) : Set ℕ) :=
    fun j₁ hj₁ j₂ hj₂ h ↦ by
      rw [mem_coe, mem_range] at hj₁ hj₂
      exact Nat.eq_of_mul_eq_mul_right hv_pos (pow_injOn_Iio_orderOf
        (hord ▸ Nat.mul_lt_mul_of_pos_right hj₁ hv_pos)
        (hord ▸ Nat.mul_lt_mul_of_pos_right hj₂ hv_pos) (Units.ext h))
  have himg : (range (p ^ k - 1)).image (fun j : ℕ ↦ ((g ^ (j * v) : Lˣ) : L)) =
      (univ.filter (fun x : L ↦ x ∈ K)).erase 0 := by
    ext x
    simp only [mem_image, mem_range, mem_erase, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, _, rfl⟩
      refine ⟨Units.ne_zero _, ?_⟩
      rw [pow_mem_fixedSubfield_iff_dvd p k hk hord]
      exact dvd_mul_left v j
    · rintro ⟨hx0, hxK⟩
      rcases exists_pow_lt_of_orderOf hord hcard (Units.mk0 x hx0) with ⟨r, hr, hru⟩
      have hrK : ((g ^ r : Lˣ) : L) ∈ K := by simpa [hru] using hxK
      rcases (pow_mem_fixedSubfield_iff_dvd p k hk hord r).mp hrK with ⟨j, rfl⟩
      refine ⟨j, by nlinarith, ?_⟩
      rw [mul_comm j v, hru]; rfl
  have herase : #((univ.filter (fun x : L ↦ x ∈ K)).erase 0) = p ^ k - 1 := by
    rw [← himg, card_image_of_injOn hinj, card_range]
  have h0 : (0 : L) ∈ univ.filter (fun x : L ↦ x ∈ K) := mem_filter.mpr ⟨mem_univ _, zero_mem K⟩
  have htot : #(univ.filter (fun x : L ↦ x ∈ K)) = p ^ k := by
    have h1 := card_erase_add_one h0
    omega
  rw [← htot, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype (fun x : L ↦ x ∈ K)

private lemma injOn_orbitMap {L : Type*} [Field L] {q v : ℕ} [NeZero v]
    {g : Lˣ} (hord : orderOf g = (q - 1) * v) :
    Set.InjOn (fun w : Fin (q - 1) × ZMod v ↦ g ^ (w.1.val * v + ZMod.val w.2)) Set.univ := by
  rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ heq
  have hv_pos : 0 < v := NeZero.pos v
  have hlt : ∀ {j : Fin (q - 1)} {i : ZMod v}, j.val * v + ZMod.val i < orderOf g :=
    fun {j i} ↦ by
      rw [hord]
      calc
        j.val * v + ZMod.val i < j.val * v + v := Nat.add_lt_add_left (ZMod.val_lt i) _
        _ = (j.val + 1) * v := by ring
        _ ≤ (q - 1) * v := Nat.mul_le_mul_right v j.isLt
  have hexp : j₁.val * v + ZMod.val i₁ = j₂.val * v + ZMod.val i₂ :=
    pow_injOn_Iio_orderOf hlt hlt heq
  have hmod : (j₁.val * v + ZMod.val i₁) % v = (j₂.val * v + ZMod.val i₂) % v :=
    congrArg (· % v) hexp
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (ZMod.val_lt i₁), Nat.mod_eq_of_lt (ZMod.val_lt i₂)] at hmod
  have hi : i₁ = i₂ := ZMod.val_injective v hmod
  subst hi
  have hj : j₁ = j₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hv_pos (Nat.add_right_cancel hexp))
  subst hj
  rfl

private lemma surj_orbitMap {L : Type*} [Field L] [Fintype L] {q v : ℕ} [NeZero v]
    {g : Lˣ} (hord : orderOf g = (q - 1) * v) (hcard : Fintype.card L = (q - 1) * v + 1) :
    Function.Surjective (fun w : Fin (q - 1) × ZMod v ↦ g ^ (w.1.val * v + ZMod.val w.2)) := by
  classical
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b h ↦ injOn_orbitMap hord (Set.mem_univ a) (Set.mem_univ b) h, by
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_units, hcard,
        Nat.add_sub_cancel]⟩
  exact hbij.2

/-- **Higher-dimensional Singer difference set theorem (prime-power form)**: for any prime `p`,
`1 ≤ k`, and `1 ≤ n`, setting `q = p ^ k`, `v = (q ^ (n + 1) - 1) / (q - 1)`,
`k₀ = (q ^ n - 1) / (q - 1)`, and `l = (q ^ (n - 1) - 1) / (q - 1)`, there exist a finite field `F`
of cardinality `q`, a finite-dimensional `F`-vector space `V` of dimension `n + 1`, a
`(q, n)`-hyperplane family `H : ZMod v → Submodule F V`, an injective point map `π : ZMod v → V`
avoiding `0`, and a `(v, k₀, l)`-difference set `D : Finset (ZMod v)` such that
`π j ∈ H i ↔ j - i ∈ D` for all `i, j : ZMod v`. -/
theorem exists_isDifferenceSet_singer_dim_prime_pow (p k n : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hn : 0 < n) :
    let q := p ^ k
    let v := (q ^ (n + 1) - 1) / (q - 1)
    let k₀ := (q ^ n - 1) / (q - 1)
    let l := (q ^ (n - 1) - 1) / (q - 1)
    ∃ (_ : NeZero v) (F V : Type) (_ : Field F) (_ : Fintype F) (_ : AddCommGroup V)
      (_ : Module F V) (_ : Module.Finite F V) (H : ZMod v → Submodule F V) (π : ZMod v → V)
      (D : Finset (ZMod v)),
      IsHyperplaneFamily q n H ∧ Function.Injective π ∧ (∀ j, π j ≠ 0) ∧
        D.IsDifferenceSet v k₀ l ∧ ∀ i j : ZMod v, π j ∈ H i ↔ j - i ∈ D := by
  classical
  intro q v k₀ l
  have : Fact p.Prime := ⟨hp⟩
  have hq : 1 < q := one_lt_pow₀ hp.one_lt hk.ne'
  have hq_sub_pos : 0 < q - 1 := by omega
  have hdvd_v : q - 1 ∣ q ^ (n + 1) - 1 := nat_sub_one_dvd_pow_sub_one q (n + 1)
  have hdvd_k₀ : q - 1 ∣ q ^ n - 1 := nat_sub_one_dvd_pow_sub_one q n
  have hdvd_l : q - 1 ∣ q ^ (n - 1) - 1 := nat_sub_one_dvd_pow_sub_one q (n - 1)
  have hv_mul : v * (q - 1) = q ^ (n + 1) - 1 := Nat.div_mul_cancel hdvd_v
  have hk₀_mul : k₀ * (q - 1) = q ^ n - 1 := Nat.div_mul_cancel hdvd_k₀
  have hl_mul : l * (q - 1) = q ^ (n - 1) - 1 := Nat.div_mul_cancel hdvd_l
  have hv_pos : 0 < v := by
    have hpow_gt : 1 < q ^ (n + 1) := one_lt_pow₀ hq (by omega)
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hv_mul; omega
  have : NeZero v := ⟨hv_pos.ne'⟩
  let L := GaloisField p ((n + 1) * k)
  cases nonempty_fintype L
  let F := fixedSubfield (L := L) p k
  let _ : Fintype F := Fintype.ofFinite F
  have hcard_L : Fintype.card L = (q - 1) * v + 1 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p ((n + 1) * k) (by positivity)]
    have hpow : p ^ ((n + 1) * k) = q ^ (n + 1) := by dsimp [q]; rw [mul_comm (n + 1) k, pow_mul]
    rw [hpow, mul_comm (q - 1) v, hv_mul]
    have h1 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  rcases IsCyclic.exists_generator (α := Lˣ) with ⟨g, hg⟩
  have hord : orderOf g = (q - 1) * v := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, ← Fintype.card_eq_nat_card,
      Fintype.card_units, hcard_L, Nat.add_sub_cancel]
  have hcard_F : Fintype.card F = q := by
    have hc := card_fixedSubfield p k hk hord hcard_L
    rwa [Nat.card_eq_fintype_card] at hc
  have hfinrank_L : Module.finrank F L = n + 1 := by
    have hpow_card : Fintype.card L = Fintype.card F ^ Module.finrank F L :=
      Module.card_eq_pow_finrank (K := F) (V := L)
    rw [hcard_F] at hpow_card
    have hcard_L' : Fintype.card L = q ^ (n + 1) := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p ((n + 1) * k) (by positivity)]
      dsimp [q]; rw [mul_comm (n + 1) k, pow_mul]
    rw [hcard_L'] at hpow_card
    exact (Nat.pow_right_injective hq hpow_card).symm
  let b : Module.Basis (Fin (n + 1)) F L := Module.finBasisOfFinrankEq F L hfinrank_L
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let f : Module.Dual F L := b.coord i₀
  have hfi₀ : f (b i₀) = 1 := by simp [f, b.coord_apply]
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, LinearMap.zero_apply] at hfi₀
    exact zero_ne_one hfi₀
  have hf_surj : Function.Surjective f := by
    intro c
    exact ⟨c • b i₀, by simp [hfi₀]⟩
  let H₀ : Submodule F L := LinearMap.ker f
  have hH₀_dim : Module.finrank F H₀ = n := by
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Module.finrank_self, hfinrank_L] at hnull
    change 1 + Module.finrank F H₀ = n + 1 at hnull
    omega
  let mulMap : Lˣ → (L ≃ₗ[F] L) := fun u ↦
    { toFun := fun x ↦ (u : L) * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun c x ↦ by
        change (u : L) * ((c : L) * x) = (c : L) * ((u : L) * x)
        ring
      invFun := fun x ↦ (u⁻¹ : L) * x
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  let H : ZMod v → Submodule F L := fun i ↦ H₀.map (mulMap (g ^ ZMod.val i)).toLinearMap
  let π : ZMod v → L := fun j ↦ ((g ^ ZMod.val j : Lˣ) : L)
  let D : Finset (ZMod v) := univ.filter fun j : ZMod v ↦ π j ∈ H₀
  have hH_dim : ∀ i : ZMod v, Module.finrank F (H i) = n := fun i ↦ by
    dsimp [H]; rw [LinearEquiv.finrank_map_eq, hH₀_dim]
  have hH_inj : Function.Injective H := by
    intro i j hij
    let u : Lˣ := g ^ ZMod.val i * (g ^ ZMod.val j)⁻¹
    have huH₀ : H₀.map (mulMap u).toLinearMap = H₀ := by
      have hmem_hi : ∀ y : L, y ∈ H i ↔ f (((g ^ ZMod.val i : Lˣ) : L)⁻¹ * y) = 0 := fun y ↦ by
        simp only [H, H₀, Submodule.mem_map, LinearMap.mem_ker, mulMap, LinearMap.coe_mk,
          AddHom.coe_mk]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa using hz
        · intro hy; exact ⟨_, hy, by simp⟩
      have hmem_hj : ∀ y : L, y ∈ H j ↔ f (((g ^ ZMod.val j : Lˣ) : L)⁻¹ * y) = 0 := fun y ↦ by
        simp only [H, H₀, Submodule.mem_map, LinearMap.mem_ker, mulMap, LinearMap.coe_mk,
          AddHom.coe_mk]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa using hz
        · intro hy; exact ⟨_, hy, by simp⟩
      ext x
      simp only [H₀, Submodule.mem_map, LinearMap.mem_ker, mulMap, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hshift := hmem_hi (((g ^ ZMod.val j : Lˣ) : L) * x)
      rw [hij, hmem_hj] at hshift
      simp only [inv_mul_cancel_left₀ (Units.ne_zero _)] at hshift
      have hu_inv : ∀ y : L, ((u : L) * y = x) ↔
          (((g ^ ZMod.val i : Lˣ) : L)⁻¹ * (((g ^ ZMod.val j : Lˣ) : L) * x) = y) := fun y ↦ by
        simp only [u, Units.val_mul, Units.val_inv_eq_inv_val]
        constructor
        · intro hy; rw [← hy]; field_simp [Units.ne_zero]
        · intro hy; rw [← hy]; field_simp [Units.ne_zero]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hy' := (hu_inv y).mp hyx
        rw [← hy'] at hy
        exact hshift.mpr hy
      · intro hx
        refine ⟨(u : L)⁻¹ * x, ?_, by simp⟩
        have hfx : f (((g ^ ZMod.val i : Lˣ) : L)⁻¹ * (((g ^ ZMod.val j : Lˣ) : L) * x)) = 0 :=
          hshift.mp hx
        have hy' : (u : L)⁻¹ * x =
            ((g ^ ZMod.val i : Lˣ) : L)⁻¹ * (((g ^ ZMod.val j : Lˣ) : L) * x) := by
          simp [u, mul_assoc, mul_left_comm]
        rwa [hy']
    have hker : LinearMap.ker (f.comp (mulMap u).toLinearMap) = LinearMap.ker f := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, mulMap, LinearMap.coe_mk, AddHom.coe_mk]
      change f ((u : L) * x) = 0 ↔ x ∈ H₀
      constructor
      · intro hx
        have hx_map : (u : L) * x ∈ H₀.map (mulMap u).toLinearMap := by
          rw [huH₀]
          exact hx
        rcases Submodule.mem_map.mp hx_map with ⟨y, hy, hyx⟩
        have hy' : (u : L) * y = (u : L) * x := hyx
        exact (mul_left_cancel₀ (Units.ne_zero u) hy') ▸ hy
      · intro hx
        have hx_map : (u : L) * x ∈ H₀.map (mulMap u).toLinearMap :=
          Submodule.mem_map_of_mem hx
        rw [huH₀] at hx_map
        exact hx_map
    let x₀ : L := b i₀
    have hx₀ : f x₀ ≠ 0 := by rw [hfi₀]; exact one_ne_zero
    let c : F := f ((u : L) * x₀) * (f x₀)⁻¹
    have hfc : ∀ x : L, f ((u : L) * x) = c * f x := fun x ↦ by
      have hmem : x - (f x * (f x₀)⁻¹) • x₀ ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx₀,
          mul_one, sub_self]
      rw [← hker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem
      simp only [LinearMap.comp_apply, mulMap, LinearMap.coe_mk, AddHom.coe_mk] at hmem
      rw [hmem]; dsimp [c]; ring
    have huc : (u : L) = (c : L) := by
      by_contra hne
      have hsub : (u : L) - (c : L) ≠ 0 := sub_ne_zero.mpr hne
      have h0 := hfc (((u : L) - (c : L))⁻¹ * x₀)
      have hf0 : f (((u : L) - (c : L)) * (((u : L) - (c : L))⁻¹ * x₀)) = 0 := by
        have hc_smul : (c : L) * (((u : L) - (c : L))⁻¹ * x₀) =
            c • (((u : L) - (c : L))⁻¹ * x₀) := rfl
        rw [sub_mul, map_sub, h0, hc_smul, map_smul, smul_eq_mul, sub_self]
      rw [mul_inv_cancel_left₀ hsub] at hf0
      exact hx₀ hf0
    have huF : (u : L) ∈ F := huc ▸ c.property
    have hj_le : ZMod.val j ≤ orderOf g := by
      have := ZMod.val_lt j
      rw [hord]
      nlinarith
    have hpow_dvd : ((g ^ (ZMod.val i + (orderOf g - ZMod.val j)) : Lˣ) : L) ∈ F := by
      have hpow_u : g ^ (ZMod.val i + (orderOf g - ZMod.val j)) = u := by
        have hsub : g ^ (orderOf g - ZMod.val j) = (g ^ ZMod.val j)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel hj_le, pow_orderOf_eq_one]
        rw [pow_add, hsub]
      rwa [hpow_u]
    rw [pow_mem_fixedSubfield_iff_dvd p k hk hord] at hpow_dvd
    have hsum_mod : (ZMod.val i + (orderOf g - ZMod.val j)) % v = 0 :=
      Nat.mod_eq_zero_of_dvd hpow_dvd
    have hadd_eq : ZMod.val i + (orderOf g - ZMod.val j) + ZMod.val j =
        ZMod.val i + (q - 1) * v := by
      omega
    have hmod_eq : ZMod.val i % v = ZMod.val j % v := by
      have h1 := congrArg (· % v) hadd_eq
      rw [Nat.add_mul_mod_self_right, Nat.add_mod, hsum_mod, zero_add, Nat.mod_mod] at h1
      exact h1.symm
    rw [Nat.mod_eq_of_lt (ZMod.val_lt i), Nat.mod_eq_of_lt (ZMod.val_lt j)] at hmod_eq
    exact ZMod.val_injective v hmod_eq
  have hHF : IsHyperplaneFamily q n H := by
    rw [isHyperplaneFamily_iff, ZMod.card]
    exact ⟨hcard_F, hfinrank_L, hv_mul, hH_inj, hH_dim⟩
  have hπ_inj : Function.Injective π := by
    intro i j hij
    have hpow : g ^ ZMod.val i = g ^ ZMod.val j := Units.ext hij
    have hlt_i : ZMod.val i < orderOf g := by
      have := ZMod.val_lt i; rw [hord]; nlinarith
    have hlt_j : ZMod.val j < orderOf g := by
      have := ZMod.val_lt j; rw [hord]; nlinarith
    exact ZMod.val_injective v (pow_injOn_Iio_orderOf hlt_i hlt_j hpow)
  have hπ_ne : ∀ j : ZMod v, π j ≠ 0 := fun j ↦ Units.ne_zero _
  have hmem_iff : ∀ i j : ZMod v, π j ∈ H i ↔ j - i ∈ D := by
    intro i j
    simp only [H, Submodule.mem_map, mulMap, LinearMap.coe_mk, AddHom.coe_mk, D, mem_filter,
      mem_univ, true_and]
    let r := (ZMod.val (j - i) + ZMod.val i) / v
    have hdiv : ZMod.val (j - i) + ZMod.val i = r * v + ZMod.val j := by
      have hval : ZMod.val ((j - i) + i) = (ZMod.val (j - i) + ZMod.val i) % v := ZMod.val_add _ _
      rw [sub_add_cancel] at hval
      rw [hval, mul_comm r v]
      exact (Nat.div_add_mod (ZMod.val (j - i) + ZMod.val i) v).symm
    have hpow_rel : π j = ((g ^ (r * v) : Lˣ) : L)⁻¹ *
        (((g ^ ZMod.val i : Lˣ) : L) * π (j - i)) := by
      dsimp [π]
      have h1 : g ^ (ZMod.val (j - i) + ZMod.val i) = g ^ (r * v + ZMod.val j) := by rw [hdiv]
      have h2 : ((g ^ (ZMod.val (j - i) + ZMod.val i) : Lˣ) : L) =
          ((g ^ (r * v + ZMod.val j) : Lˣ) : L) := congrArg Units.val h1
      rw [pow_add, pow_add, Units.val_mul, Units.val_mul] at h2
      calc
        ((g ^ ZMod.val j : Lˣ) : L)
            = ((g ^ (r * v) : Lˣ) : L)⁻¹ * (((g ^ (r * v) : Lˣ) : L) *
                ((g ^ ZMod.val j : Lˣ) : L)) := by
              rw [inv_mul_cancel_left₀ (Units.ne_zero _)]
        _ = ((g ^ (r * v) : Lˣ) : L)⁻¹ *
              (((g ^ ZMod.val i : Lˣ) : L) * ((g ^ ZMod.val (j - i) : Lˣ) : L)) := by
              rw [← h2]; ring
    have hcF : ((g ^ (r * v) : Lˣ) : L) ∈ F :=
      (pow_mem_fixedSubfield_iff_dvd p k hk hord (r * v)).mpr (dvd_mul_left v r)
    have hcinvF : ((g ^ (r * v) : Lˣ) : L)⁻¹ ∈ F := inv_mem hcF
    constructor
    · rintro ⟨y, hy, hy_eq⟩
      have hy_val : π (j - i) = ((g ^ (r * v) : Lˣ) : L) * y := by
        calc
          π (j - i) = ((g ^ ZMod.val i : Lˣ) : L)⁻¹ *
              (((g ^ ZMod.val i : Lˣ) : L) * π (j - i)) := by
            rw [inv_mul_cancel_left₀ (Units.ne_zero _)]
          _ = ((g ^ ZMod.val i : Lˣ) : L)⁻¹ * (((g ^ (r * v) : Lˣ) : L) * π j) := by
            rw [hpow_rel]; simp [← mul_assoc]
          _ = ((g ^ (r * v) : Lˣ) : L) * (((g ^ ZMod.val i : Lˣ) : L)⁻¹ * π j) := by ring
          _ = ((g ^ (r * v) : Lˣ) : L) * y := by
            rw [← hy_eq, inv_mul_cancel_left₀ (Units.ne_zero _)]
      rw [hy_val]
      exact H₀.smul_mem ⟨_, hcF⟩ hy
    · intro hji
      refine ⟨((g ^ (r * v) : Lˣ) : L)⁻¹ * π (j - i), H₀.smul_mem ⟨_, hcinvF⟩ hji, ?_⟩
      rw [hpow_rel]; ring
  have horbit_count : ∀ (S : Submodule F L),
      Nat.card S = (q - 1) * #(univ.filter fun j : ZMod v ↦ π j ∈ S) + 1 := fun S ↦ by
    let _ : Fintype S := Fintype.ofFinite S
    let phi : Fin (q - 1) × ZMod v → L := fun w ↦
      ((g ^ (w.1.val * v + ZMod.val w.2) : Lˣ) : L)
    have hphi_inj : Function.Injective phi := fun a b h ↦
      injOn_orbitMap hord (Set.mem_univ a) (Set.mem_univ b) (Units.ext h)
    have hS_erase : #(univ.filter fun x : L ↦ x ∈ S ∧ x ≠ 0) =
        #((univ.filter fun w : Fin (q - 1) × ZMod v ↦ phi w ∈ S).image phi) := by
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hxS, hx0⟩
        rcases surj_orbitMap hord hcard_L (Units.mk0 x hx0) with ⟨w, hw⟩
        have hw_val : phi w = x := congrArg Units.val hw
        exact ⟨w, hw_val.symm ▸ hxS, hw_val⟩
      · rintro ⟨w, hwS, rfl⟩
        exact ⟨hwS, Units.ne_zero _⟩
    have hdom_eq : (univ.filter fun w : Fin (q - 1) × ZMod v ↦ phi w ∈ S) =
        (univ : Finset (Fin (q - 1))) ×ˢ (univ.filter fun j : ZMod v ↦ π j ∈ S) := by
      ext ⟨c, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_product]
      have hphi_eq : phi (c, j) = ((g ^ (c.val * v) : Lˣ) : L) * π j := by
        simp [phi, π, pow_add]
      have hcF : ((g ^ (c.val * v) : Lˣ) : L) ∈ F :=
        (pow_mem_fixedSubfield_iff_dvd p k hk hord (c.val * v)).mpr (dvd_mul_left v c.val)
      have hc0 : ((g ^ (c.val * v) : Lˣ) : L) ≠ 0 := Units.ne_zero _
      rw [hphi_eq]
      constructor
      · intro hmul
        have hinv := S.smul_mem ⟨_, inv_mem hcF⟩ hmul
        change ((g ^ (c.val * v) : Lˣ) : L)⁻¹ * (((g ^ (c.val * v) : Lˣ) : L) * π j) ∈ S at hinv
        rwa [inv_mul_cancel_left₀ hc0] at hinv
      · intro hjS
        exact S.smul_mem ⟨_, hcF⟩ hjS
    rw [card_image_of_injective _ hphi_inj, hdom_eq, card_product, card_univ,
      Fintype.card_fin] at hS_erase
    have hS_tot : Nat.card S = #(univ.filter fun x : L ↦ x ∈ S) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype (fun x : L ↦ x ∈ S)
    have h0S : (0 : L) ∈ univ.filter fun x : L ↦ x ∈ S := mem_filter.mpr ⟨mem_univ _, S.zero_mem⟩
    have hsplit : #(univ.filter fun x : L ↦ x ∈ S) =
        #(univ.filter fun x : L ↦ x ∈ S ∧ x ≠ 0) + 1 := by
      have h1 := card_erase_add_one h0S
      have herase_eq : (univ.filter fun x : L ↦ x ∈ S).erase 0 =
          univ.filter fun x : L ↦ x ∈ S ∧ x ≠ 0 := by
        ext x; simp [and_comm]
      rw [herase_eq] at h1
      omega
    rw [hS_tot, hsplit, hS_erase]
  have hD_card : #D = k₀ := by
    let _ : Fintype H₀ := Fintype.ofFinite H₀
    have hH₀_card : Nat.card H₀ = q ^ n := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := H₀), hcard_F,
        hH₀_dim]
    have horb := horbit_count H₀
    rw [hH₀_card] at horb
    have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
    have hpow_split : q ^ n = (q - 1) * k₀ + 1 := by
      rw [← Nat.sub_add_cancel h1, ← hk₀_mul, mul_comm k₀ (q - 1)]
    have hmul : (q - 1) * #D = (q - 1) * k₀ := by
      dsimp only [D] at horb ⊢
      omega
    exact Nat.eq_of_mul_eq_mul_left hq_sub_pos hmul
  have hD_ds : D.IsDifferenceSet v k₀ l := by
    rw [isDifferenceSet_iff, ZMod.card]
    refine ⟨rfl, hD_card, fun d hd ↦ ?_⟩
    have hbij : (D ×ˢ D).filter (fun w ↦ w.1 - w.2 = d) =
        (D.filter (fun j ↦ j + d ∈ D)).image (fun j ↦ (j + d, j)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        have ha_eq : a = b + d := eq_add_of_sub_eq' hab
        subst ha_eq
        exact ⟨b, ⟨hb, ha⟩, rfl, rfl⟩
      · rintro ⟨j, ⟨hj, hjd⟩, rfl, rfl⟩
        exact ⟨⟨hjd, hj⟩, add_sub_cancel_left j d⟩
    rw [hbij, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    have hfilt_eq : D.filter (fun j ↦ j + d ∈ D) =
        univ.filter (fun j : ZMod v ↦ π j ∈ (H 0 ⊓ H (-d) : Submodule F L)) := by
      ext j
      simp only [D, mem_filter, mem_univ, true_and, Submodule.mem_inf]
      have h0 : π j ∈ H 0 ↔ j ∈ D := by simpa [D] using hmem_iff 0 j
      have hd' : π j ∈ H (-d) ↔ j + d ∈ D := by
        rw [hmem_iff (-d) j, sub_neg_eq_add]
      simp only [D, mem_filter, mem_univ, true_and] at h0 hd'
      exact and_congr h0.symm hd'.symm
    rw [hfilt_eq]
    have h0_ne : (0 : ZMod v) ≠ -d := by
      intro h0
      exact hd (neg_eq_zero.mp h0.symm)
    have hinf_card := hHF.card_inf_eq h0_ne
    have horb := horbit_count (H 0 ⊓ H (-d) : Submodule F L)
    rw [hinf_card] at horb
    have h1 : 1 ≤ q ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    have hpow_split : q ^ (n - 1) = (q - 1) * l + 1 := by
      rw [← Nat.sub_add_cancel h1, ← hl_mul, mul_comm l (q - 1)]
    have hmul : (q - 1) * #(univ.filter fun j : ZMod v ↦ π j ∈ (H 0 ⊓ H (-d) : Submodule F L)) =
        (q - 1) * l := by omega
    exact Nat.eq_of_mul_eq_mul_left hq_sub_pos hmul
  exact ⟨inferInstance, F, L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, H, π, D, hHF, hπ_inj, hπ_ne, hD_ds, hmem_iff⟩

/-- **Higher-dimensional Singer difference set theorem**: for every prime power `q` and every
`1 ≤ n`, setting `v = (q ^ (n + 1) - 1) / (q - 1)`, `k₀ = (q ^ n - 1) / (q - 1)`, and
`l = (q ^ (n - 1) - 1) / (q - 1)`, there exists a `(v, k₀, l)`-difference set in `ZMod v`. -/
theorem exists_isDifferenceSet_singer_dim {q : ℕ} (hq : IsPrimePow q) {n : ℕ} (hn : 0 < n) :
    let v := (q ^ (n + 1) - 1) / (q - 1)
    let k₀ := (q ^ n - 1) / (q - 1)
    let l := (q ^ (n - 1) - 1) / (q - 1)
    ∃ (_ : NeZero v) (D : Finset (ZMod v)), D.IsDifferenceSet v k₀ l := by
  rcases hq with ⟨p, k, hp, hk, rfl⟩
  rcases exists_isDifferenceSet_singer_dim_prime_pow p k n hp.nat_prime hk hn with
    ⟨hv, _, _, _, _, _, _, _, _, _, D, _, _, _, hD, _⟩
  exact ⟨hv, D, hD⟩

/-- The Singer ambient size `(q ^ (n + 1) - 1) / (q - 1)` is nonzero whenever `q` is a prime
power. -/
lemma neZero_singerDim {q n : ℕ} (hq : IsPrimePow q) :
    NeZero ((q ^ (n + 1) - 1) / (q - 1)) := by
  have hq1 : 1 < q := hq.one_lt
  have hdvd : q - 1 ∣ q ^ (n + 1) - 1 := nat_sub_one_dvd_pow_sub_one q (n + 1)
  have hmul : ((q ^ (n + 1) - 1) / (q - 1)) * (q - 1) = q ^ (n + 1) - 1 :=
    Nat.div_mul_cancel hdvd
  have hpow : 1 < q ^ (n + 1) := one_lt_pow₀ hq1 (Nat.succ_ne_zero n)
  exact ⟨fun h0 ↦ by rw [h0, zero_mul] at hmul; omega⟩

/-- A chosen higher-dimensional Singer difference set in `ZMod ((q ^ (n + 1) - 1) / (q - 1))`
when `q` is a prime power and `1 ≤ n`, and `∅` otherwise. -/
@[expose] noncomputable def singerDimDifferenceSet (q n : ℕ) :
    Finset (ZMod ((q ^ (n + 1) - 1) / (q - 1))) :=
  by classical exact
    if h : IsPrimePow q ∧ 0 < n then
      let _ := neZero_singerDim (n := n) h.1
      (exists_isDifferenceSet_singer_dim h.1 h.2).choose_spec.choose
    else ∅

/-- Definitional unfolding of `Finset.singerDimDifferenceSet`. -/
lemma singerDimDifferenceSet_def (q n : ℕ) :
    singerDimDifferenceSet q n =
      by classical exact
        if h : IsPrimePow q ∧ 0 < n then
          let _ := neZero_singerDim (n := n) h.1
          (exists_isDifferenceSet_singer_dim h.1 h.2).choose_spec.choose
        else ∅ :=
  rfl

/-- When `q` is a prime power and `1 ≤ n`, `Finset.singerDimDifferenceSet q n` is a
`((q ^ (n + 1) - 1) / (q - 1), (q ^ n - 1) / (q - 1), (q ^ (n - 1) - 1) / (q - 1))`-difference
set. -/
theorem isDifferenceSet_singerDimDifferenceSet {q n : ℕ} (hq : IsPrimePow q) (hn : 0 < n) :
    let _ : NeZero ((q ^ (n + 1) - 1) / (q - 1)) := neZero_singerDim hq
    (singerDimDifferenceSet q n).IsDifferenceSet
      ((q ^ (n + 1) - 1) / (q - 1)) ((q ^ n - 1) / (q - 1)) ((q ^ (n - 1) - 1) / (q - 1)) := by
  classical
  let _ : NeZero ((q ^ (n + 1) - 1) / (q - 1)) := neZero_singerDim hq
  dsimp only [singerDimDifferenceSet]
  split_ifs with h
  · convert (exists_isDifferenceSet_singer_dim hq hn).choose_spec.choose_spec using 1
  · exfalso; exact h ⟨hq, hn⟩

/-- Cardinality of `Finset.singerDimDifferenceSet q n` for a prime power `q` and `1 ≤ n`. -/
@[simp, grind =]
theorem card_singerDimDifferenceSet {q n : ℕ} (hq : IsPrimePow q) (hn : 0 < n) :
    #(singerDimDifferenceSet q n) = (q ^ n - 1) / (q - 1) := by
  let _ : NeZero ((q ^ (n + 1) - 1) / (q - 1)) := neZero_singerDim hq
  exact (isDifferenceSet_singerDimDifferenceSet hq hn).card

end SingerHigherDim

section Witnesses

/-- Non-vacuity witness (`n = 3, q = 2`, realizing `PG(3, 2)`): `{0, 1, 2, 7, 9, 12, 13}` is a
`(15, 7, 3)`-difference set in `ZMod 15`. -/
theorem isDifferenceSet_pg_three_two :
    ({0, 1, 2, 7, 9, 12, 13} : Finset (ZMod 15)).IsDifferenceSet 15 7 3 := by
  rw [isDifferenceSet_iff, ZMod.card 15]
  decide

end Witnesses

end Finset
