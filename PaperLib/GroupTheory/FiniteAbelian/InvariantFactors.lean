module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Data.ZMod.Torsion

/-!
# Canonical Invariant Factors of Finite Abelian Groups

This module establishes the canonical invariant-factor decomposition of finite abelian groups,
explicit Bézout GCD--LCM cyclic recombination, and invariant-factor formulas for group order,
exponent, cyclicity, and minimal generator rank, together with multiplicative counterparts.

## Main declarations

- `ZMod.prodGcdLcmAddEquiv`: computable Bézout GCD--LCM cyclic recombination
  $\mathbb{Z}/a\mathbb{Z} \times \mathbb{Z}/b\mathbb{Z} \simeq_+
  \mathbb{Z}/\gcd(a, b)\mathbb{Z} \times \mathbb{Z}/\mathrm{lcm}(a, b)\mathbb{Z}$.
- `AddCommGroup.IsInvariantFactorChain`: divisibility chain $1 < d_1 \mid \cdots \mid d_r$.
- `AddCommGroup.invariantFactors`, `AddCommGroup.existsUnique_invariantFactors`,
  `AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq`: canonical invariant factors and
  isomorphism classification.
- `AddCommGroup.prod_invariantFactors`, `AddCommGroup.getLastD_invariantFactors_eq_exponent`,
  `AddCommGroup.isAddCyclic_iff_length_invariantFactors_le_one`,
  `AddCommGroup.rank_eq_length_invariantFactors`: order, exponent, cyclicity, and rank formulas
  (alongside `AddGroup.exponent_dvd_nat_card` and `AddMonoid.exists_addOrderOf_eq_exponent`).
- `CommGroup.invariantFactors`, `CommGroup.existsUnique_invariantFactors`,
  `CommGroup.nonempty_mulEquiv_iff_invariantFactors_eq`: multiplicative counterparts (alongside
  `Group.exponent_dvd_nat_card` and `Monoid.exists_orderOf_eq_exponent`).
-/

public section

open scoped DirectSum

namespace ZMod

private def zmodLinHom {a b k : ℕ} (ca cb : ℤ)
    (ha : (k : ℤ) ∣ (a : ℤ) * ca) (hb : (k : ℤ) ∣ (b : ℤ) * cb) : ZMod a × ZMod b →+ ZMod k :=
  (ZMod.lift a ⟨zmultiplesHom (ZMod k) (ca : ZMod k), by
      rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Int.cast_natCast a, ← Int.cast_mul,
        ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ha⟩).comp (.fst (ZMod a) (ZMod b)) +
  (ZMod.lift b ⟨zmultiplesHom (ZMod k) (cb : ZMod k), by
      rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Int.cast_natCast b, ← Int.cast_mul,
        ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hb⟩).comp (.snd (ZMod a) (ZMod b))

private lemma zmodLinHom_intCast {a b k : ℕ} (ca cb : ℤ)
    (ha : (k : ℤ) ∣ (a : ℤ) * ca) (hb : (k : ℤ) ∣ (b : ℤ) * cb) (x y : ℤ) :
    zmodLinHom ca cb ha hb (x, y) = ((ca * x + cb * y : ℤ) : ZMod k) := by
  simp only [zmodLinHom, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_fst,
    AddMonoidHom.coe_snd, ZMod.lift_coe, zmultiplesHom_apply, zsmul_eq_mul, Int.cast_add,
    Int.cast_mul]; ring

private lemma mul_div_gcd_eq_lcm (a b : ℕ) : a * (b / Nat.gcd a b) = Nat.lcm a b := by
  rcases a.eq_zero_or_pos with rfl | ha; · simp
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left b ha)
  rw [← mul_assoc, mul_comm (Nat.gcd a b) a, mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b), Nat.gcd_mul_lcm]

private lemma dvd_mul_scale {m d k : ℕ} (u : ℤ) (hmk : m * d = k) :
    (k : ℤ) ∣ (m : ℤ) * (u * (d : ℤ)) :=
  ⟨u, by have h1 : (m : ℤ) * d = k := mod_cast hmk; linear_combination u * h1⟩

private abbrev bezLeft (a b : ℕ) : ℤ :=
  Int.gcdA ↑(a / Nat.gcd a b) ↑(b / Nat.gcd a b) * ↑(a / Nat.gcd a b)

private abbrev bezRight (a b : ℕ) : ℤ :=
  Int.gcdB ↑(a / Nat.gcd a b) ↑(b / Nat.gcd a b) * ↑(b / Nat.gcd a b)

private lemma bezLeft_add_bezRight {a b : ℕ} (ha : 0 < a) : bezLeft a b + bezRight a b = 1 := by
  have hcop := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)).gcd_eq_one
  have hab := Int.gcd_eq_gcd_ab (↑(a / Nat.gcd a b) : ℤ) (↑(b / Nat.gcd a b) : ℤ)
  rw [Int.gcd_natCast_natCast, hcop, Nat.cast_one] at hab
  dsimp only [bezLeft, bezRight]; linarith

private def prodGcdLcmFwdPosHom (a b : ℕ) :
    ZMod a × ZMod b →+ ZMod (Nat.gcd a b) × ZMod (Nat.lcm a b) :=
  (zmodLinHom 1 (-1) (by simpa using Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b))
    (by simpa using (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)).neg_right)).prod
  (zmodLinHom (bezRight a b) (bezLeft a b) (dvd_mul_scale _ (mul_div_gcd_eq_lcm a b))
    (dvd_mul_scale _ (Nat.lcm_comm b a ▸ Nat.gcd_comm b a ▸ mul_div_gcd_eq_lcm b a)))

private def prodGcdLcmInvPosHom (a b : ℕ) :
    ZMod (Nat.gcd a b) × ZMod (Nat.lcm a b) →+ ZMod a × ZMod b :=
  (zmodLinHom (bezLeft a b) 1 (dvd_mul_scale _ (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)))
    (by simpa using Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left a b))).prod
  (zmodLinHom (-bezRight a b) 1 (mul_neg (Nat.gcd a b : ℤ) (bezRight a b) ▸
      (dvd_mul_scale _ (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b))).neg_right)
    (by simpa using Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right a b)))

private def prodGcdLcmPosAddEquiv {a b : ℕ} (ha : 0 < a) :
    ZMod a × ZMod b ≃+ ZMod (Nat.gcd a b) × ZMod (Nat.lcm a b) where
  toFun := prodGcdLcmFwdPosHom a b
  invFun := prodGcdLcmInvPosHom a b
  left_inv := by
    rintro ⟨x, y⟩; obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y; have hbez := bezLeft_add_bezRight (b := b) ha
    simp only [prodGcdLcmFwdPosHom, prodGcdLcmInvPosHom, AddMonoidHom.prod_apply,
      zmodLinHom_intCast]
    exact Prod.ext (congrArg (Int.cast (R := ZMod a)) (by linear_combination x * hbez))
      (congrArg (Int.cast (R := ZMod b)) (by linear_combination y * hbez))
  right_inv := by
    rintro ⟨w, z⟩; obtain ⟨w, rfl⟩ := ZMod.intCast_surjective w
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z; have hbez := bezLeft_add_bezRight (b := b) ha
    simp only [prodGcdLcmFwdPosHom, prodGcdLcmInvPosHom, AddMonoidHom.prod_apply,
      zmodLinHom_intCast]
    exact Prod.ext
      (congrArg (Int.cast (R := ZMod (Nat.gcd a b))) (by linear_combination w * hbez))
      (congrArg (Int.cast (R := ZMod (Nat.lcm a b))) (by linear_combination z * hbez))
  map_add' := (prodGcdLcmFwdPosHom a b).map_add

/-- Explicit computable Bézout additive group isomorphism
$\mathbb{Z}/a\mathbb{Z} \times \mathbb{Z}/b\mathbb{Z} \simeq_+
\mathbb{Z}/\gcd(a, b)\mathbb{Z} \times \mathbb{Z}/\mathrm{lcm}(a, b)\mathbb{Z}$
for all $a, b \in \mathbb{N}$: coordinate swap when $a = 0$, the identity when $a > 0$ and
$b = 0$, and explicit Bézout recombination via `Int.gcdA` and `Int.gcdB` when $a, b > 0$. -/
def prodGcdLcmAddEquiv : (a b : ℕ) → ZMod a × ZMod b ≃+ ZMod (Nat.gcd a b) × ZMod (Nat.lcm a b)
  | 0, b =>
    AddEquiv.prodComm.trans ((ZMod.ringEquivCongr (Nat.gcd_zero_left b).symm).toAddEquiv.prodCongr
      (ZMod.ringEquivCongr (Nat.lcm_zero_left b).symm).toAddEquiv)
  | a + 1, 0 =>
    (ZMod.ringEquivCongr (Nat.gcd_zero_right (a + 1)).symm).toAddEquiv.prodCongr
      (ZMod.ringEquivCongr (Nat.lcm_zero_right (a + 1)).symm).toAddEquiv
  | a + 1, b + 1 => prodGcdLcmPosAddEquiv (b := b + 1) (Nat.succ_pos a)

/-- When $a = 0$, `ZMod.prodGcdLcmAddEquiv 0 b` is coordinate swap followed by congruence casts. -/
theorem prodGcdLcmAddEquiv_zero_left (b : ℕ) :
    prodGcdLcmAddEquiv 0 b = AddEquiv.prodComm.trans
      ((ZMod.ringEquivCongr (Nat.gcd_zero_left b).symm).toAddEquiv.prodCongr
        (ZMod.ringEquivCongr (Nat.lcm_zero_left b).symm).toAddEquiv) := by rfl

/-- When $a \neq 0$ and $b = 0$, `ZMod.prodGcdLcmAddEquiv a 0` is the congruence identity. -/
theorem prodGcdLcmAddEquiv_zero_right {a : ℕ} (ha : a ≠ 0) :
    prodGcdLcmAddEquiv a 0 = (ZMod.ringEquivCongr (Nat.gcd_zero_right a).symm).toAddEquiv.prodCongr
      (ZMod.ringEquivCongr (Nat.lcm_zero_right a).symm).toAddEquiv := by
  rcases a with _ | a; · exact (ha rfl).elim
  rw [prodGcdLcmAddEquiv]

/-- Explicit Bézout formula for `ZMod.prodGcdLcmAddEquiv a b` on integer casts ($a, b > 0$). -/
@[simp]
theorem prodGcdLcmAddEquiv_intCast {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x y : ℤ) :
    prodGcdLcmAddEquiv a b (x, y) =
      (((x - y : ℤ) : ZMod (Nat.gcd a b)),
       ((Int.gcdB ↑(a / Nat.gcd a b) ↑(b / Nat.gcd a b) * ↑(b / Nat.gcd a b) * x +
         Int.gcdA ↑(a / Nat.gcd a b) ↑(b / Nat.gcd a b) * ↑(a / Nat.gcd a b) * y : ℤ) :
           ZMod (Nat.lcm a b))) := by
  rcases a with _ | a; · cases ha
  rcases b with _ | b; · cases hb
  change prodGcdLcmFwdPosHom (a + 1) (b + 1) (x, y) = _
  simp only [prodGcdLcmFwdPosHom, AddMonoidHom.prod_apply, zmodLinHom_intCast]
  exact Prod.ext (congrArg Int.cast (by ring)) (congrArg Int.cast (by ring))

/-- Explicit Bézout formula for `(ZMod.prodGcdLcmAddEquiv a b).symm` on integer casts
($a, b > 0$). -/
@[simp]
theorem prodGcdLcmAddEquiv_symm_intCast {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (w z : ℤ) :
    (prodGcdLcmAddEquiv a b).symm (w, z) =
      (((z + Int.gcdA ↑(a / Nat.gcd a b) ↑(b / Nat.gcd a b) * ↑(a / Nat.gcd a b) * w : ℤ) :
          ZMod a),
       ((z - Int.gcdB ↑(a / Nat.gcd a b) ↑(b / Nat.gcd a b) * ↑(b / Nat.gcd a b) * w : ℤ) :
          ZMod b)) := by
  rcases a with _ | a; · cases ha
  rcases b with _ | b; · cases hb
  change prodGcdLcmInvPosHom (a + 1) (b + 1) (w, z) = _
  simp only [prodGcdLcmInvPosHom, AddMonoidHom.prod_apply, zmodLinHom_intCast]
  exact Prod.ext (congrArg Int.cast (by ring)) (congrArg Int.cast (by ring))

end ZMod

namespace AddCommGroup

/-! ### Invariant-factor chains -/

/-- A finite list $d = [d_1, \dots, d_r]$ of natural numbers is an invariant-factor chain if
every entry satisfies $1 < d_i$ and consecutive entries satisfy $d_i \mid d_{i+1}$. -/
def IsInvariantFactorChain (d : List ℕ) : Prop := (∀ x ∈ d, 1 < x) ∧ d.IsChain (· ∣ ·)

/-- Definitional unfolding of `AddCommGroup.IsInvariantFactorChain`. -/
theorem isInvariantFactorChain_def (d : List ℕ) :
    IsInvariantFactorChain d = ((∀ x ∈ d, 1 < x) ∧ d.IsChain (· ∣ ·)) := by rfl

/-- Characterization of `AddCommGroup.IsInvariantFactorChain` by $> 1$ entries and divisibility. -/
@[grind =]
theorem isInvariantFactorChain_iff {d : List ℕ} :
    IsInvariantFactorChain d ↔ (∀ x ∈ d, 1 < x) ∧ d.IsChain (· ∣ ·) := by rfl

/-- The empty list is vacuously an invariant-factor chain. -/
@[simp]
theorem isInvariantFactorChain_nil : IsInvariantFactorChain [] := ⟨by simp, .nil⟩

/-- A singleton list `[n]` is an invariant-factor chain if and only if $1 < n$. -/
@[simp]
theorem isInvariantFactorChain_singleton_iff {n : ℕ} :
    IsInvariantFactorChain [n] ↔ 1 < n := by simp [isInvariantFactorChain_iff]

/-- Recursive characterization of an invariant-factor chain of length at least $2$. -/
theorem isInvariantFactorChain_cons_cons_iff {a b : ℕ} {l : List ℕ} :
    IsInvariantFactorChain (a :: b :: l) ↔ 1 < a ∧ a ∣ b ∧ IsInvariantFactorChain (b :: l) := by
  simp only [isInvariantFactorChain_iff, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
  tauto

/-- Every entry of an invariant-factor chain is strictly greater than $1$. -/
theorem IsInvariantFactorChain.one_lt {d : List ℕ} (hd : IsInvariantFactorChain d)
    {x : ℕ} (hx : x ∈ d) : 1 < x := hd.1 x hx

/-- Every entry of an invariant-factor chain is strictly positive. -/
theorem IsInvariantFactorChain.pos {d : List ℕ} (hd : IsInvariantFactorChain d)
    {x : ℕ} (hx : x ∈ d) : 0 < x := Nat.zero_lt_of_lt (hd.one_lt hx)

/-- Dropping the last entry of an invariant-factor chain preserves the chain property. -/
theorem IsInvariantFactorChain.dropLast {d : List ℕ} (hd : IsInvariantFactorChain d) :
    IsInvariantFactorChain d.dropLast :=
  ⟨fun x hx ↦ hd.1 x (List.dropLast_subset d hx), hd.2.dropLast⟩

/-- In an invariant-factor chain $d$, $i \le j$ implies $d_i \mid d_j$. -/
theorem IsInvariantFactorChain.dvd_of_le {d : List ℕ} (hd : IsInvariantFactorChain d)
    {i j : Fin d.length} (hij : i ≤ j) : d[i] ∣ d[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt; · exact dvd_rfl
  have : IsTrans ℕ (· ∣ ·) := ⟨fun _ _ _ ↦ Nat.dvd_trans⟩
  exact List.pairwise_iff_getElem.mp
    (List.isChain_iff_pairwise.mp hd.2) i.val j.val i.isLt j.isLt hlt

/-- Every entry of a nonempty invariant-factor chain divides its last entry. -/
theorem IsInvariantFactorChain.dvd_getLast {d : List ℕ} (hd : IsInvariantFactorChain d)
    (hne : d ≠ []) {x : ℕ} (hx : x ∈ d) : x ∣ d.getLast hne := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx; rw [List.getLast_eq_getElem hne]
  exact hd.dvd_of_le (i := ⟨i, hi⟩)
    (j := ⟨d.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one⟩)
    (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi))

/-- Positive witness on `List ℕ`: `[2, 6]` is an invariant-factor chain. -/
theorem isInvariantFactorChain_two_six : IsInvariantFactorChain [2, 6] := by
  rw [isInvariantFactorChain_cons_cons_iff, isInvariantFactorChain_singleton_iff]; decide

/-- Negative witness on `List ℕ`: `[4, 6]` is not an invariant-factor chain since $4 \nmid 6$. -/
theorem not_isInvariantFactorChain_four_six : ¬ IsInvariantFactorChain [4, 6] := by
  rw [isInvariantFactorChain_cons_cons_iff, isInvariantFactorChain_singleton_iff]; decide

/-! ### Existence and uniqueness of canonical invariant factors -/

private local instance instUniquePiNil : Unique (∀ i : Fin ([] : List ℕ).length, ZMod [][i]) where
  default i := Fin.elim0 i
  uniq _ := funext fun i ↦ Fin.elim0 i

private def piConsAddEquiv (a : ℕ) (l : List ℕ) :
    (∀ i : Fin (a :: l).length, ZMod (a :: l)[i]) ≃+ ZMod a × ∀ i : Fin l.length, ZMod l[i] where
  toFun f := (f ⟨0, by simp⟩, fun i ↦ f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by rcases p with ⟨_, _⟩; ext1 <;> rfl
  map_add' _ _ := rfl

private theorem exists_gcd_sweep (a : ℕ) (l : List ℕ) (ha : 0 < a) (hl : ∀ x ∈ l, 0 < x) :
    ∃ (c : ℕ) (l' : List ℕ),
      l'.length = l.length ∧ 0 < c ∧ (∀ y ∈ l', 0 < y) ∧ c ∣ a ∧ (∀ y ∈ l', c ∣ y) ∧
      (∀ k : ℕ, k ∣ a → (∀ x ∈ l, k ∣ x) → k ∣ c ∧ ∀ y ∈ l', k ∣ y) ∧
      Nonempty ((ZMod a × ∀ i : Fin l.length, ZMod l[i]) ≃+
        (ZMod c × ∀ i : Fin l'.length, ZMod l'[i])) := by
  induction l generalizing a with
  | nil => exact ⟨a, [], rfl, ha, by simp, dvd_rfl, by simp, fun _ h _ ↦ ⟨h, by simp⟩, ⟨.refl _⟩⟩
  | cons b rest ih =>
    rcases List.forall_mem_cons.mp hl with ⟨hb, hrest⟩
    obtain ⟨c, rest', hlen, hc_pos, hrest'_pos, hc_dvd_g, hc_dvd_rest', hk_prop, ⟨e_rest⟩⟩ :=
      ih (Nat.gcd a b) (Nat.gcd_pos_of_pos_left b ha) hrest
    refine ⟨c, Nat.lcm a b :: rest', by simp [hlen], hc_pos,
      List.forall_mem_cons.mpr ⟨Nat.lcm_pos ha hb, hrest'_pos⟩,
      dvd_trans hc_dvd_g (Nat.gcd_dvd_left a b), List.forall_mem_cons.mpr
        ⟨dvd_trans hc_dvd_g (dvd_trans (Nat.gcd_dvd_right a b) (Nat.dvd_lcm_right a b)),
         hc_dvd_rest'⟩, fun k hka hk_all ↦ ?_, ⟨?_⟩⟩
    · rcases List.forall_mem_cons.mp hk_all with ⟨hkb, hk_rest⟩
      obtain ⟨hkc, hk_rest'⟩ := hk_prop k (Nat.dvd_gcd hka hkb) hk_rest
      exact ⟨hkc, List.forall_mem_cons.mpr ⟨dvd_trans hka (Nat.dvd_lcm_left a b), hk_rest'⟩⟩
    · exact ((AddEquiv.refl (ZMod a)).prodCongr (piConsAddEquiv b rest)).trans <|
        AddEquiv.prodAssoc.symm.trans <|
        ((ZMod.prodGcdLcmAddEquiv a b).prodCongr (.refl _)).trans <|
        AddEquiv.prodAssoc.trans <| ((AddEquiv.refl _).prodCongr AddEquiv.prodComm).trans <|
        AddEquiv.prodAssoc.symm.trans <| (e_rest.prodCongr (.refl _)).trans <|
        AddEquiv.prodAssoc.trans <| ((AddEquiv.refl _).prodCongr AddEquiv.prodComm).trans <|
        (AddEquiv.refl _).prodCongr (piConsAddEquiv (Nat.lcm a b) rest').symm

private theorem exists_divisibility_chain (m : ℕ) :
    ∀ (l : List ℕ), l.length = m → (∀ x ∈ l, 0 < x) →
      ∃ c : List ℕ, (∀ x ∈ c, 0 < x) ∧ c.IsChain (· ∣ ·) ∧
        (∀ k : ℕ, (∀ x ∈ l, k ∣ x) → ∀ y ∈ c, k ∣ y) ∧
        Nonempty ((∀ i : Fin l.length, ZMod l[i]) ≃+ ∀ i : Fin c.length, ZMod c[i]) := by
  induction m with
  | zero =>
    rintro l hlen _; obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact ⟨[], by simp, .nil, fun _ _ ↦ by simp, ⟨.refl _⟩⟩
  | succ m ih =>
    rintro (_ | ⟨a, rest⟩) hlen hl_pos; · simp at hlen
    rcases List.forall_mem_cons.mp hl_pos with ⟨ha, hrest_pos⟩
    obtain ⟨c₁, l', hl'_len, hc₁_pos, hl'_pos, _, hc₁_dvd_l', hk_sweep, ⟨e_sweep⟩⟩ :=
      exists_gcd_sweep a rest ha hrest_pos
    obtain ⟨ctail, hctail_pos, hctail_chain, hk_tail, ⟨e_tail⟩⟩ :=
      ih l' (hl'_len.trans (Nat.succ.inj hlen)) hl'_pos
    have hc₁_ctail : ∀ y ∈ ctail, c₁ ∣ y := hk_tail c₁ hc₁_dvd_l'
    refine ⟨c₁ :: ctail, List.forall_mem_cons.mpr ⟨hc₁_pos, hctail_pos⟩,
      hctail_chain.cons fun y hy ↦ hc₁_ctail y (List.mem_of_mem_head? hy),
      fun k hk_all ↦ ?_, ⟨(piConsAddEquiv a rest).trans <| e_sweep.trans <|
        ((AddEquiv.refl _).prodCongr e_tail).trans (piConsAddEquiv c₁ ctail).symm⟩⟩
    rcases List.forall_mem_cons.mp hk_all with ⟨hka, hk_rest⟩
    obtain ⟨hkc₁, hk_l'⟩ := hk_sweep k hka hk_rest
    exact List.forall_mem_cons.mpr ⟨hkc₁, hk_tail k hk_l'⟩

private theorem drop_ones_chain (c : List ℕ) (hc_pos : ∀ x ∈ c, 0 < x)
    (hc_chain : c.IsChain (· ∣ ·)) : ∃ d : List ℕ, IsInvariantFactorChain d ∧
      Nonempty ((∀ i : Fin c.length, ZMod c[i]) ≃+ ∀ i : Fin d.length, ZMod d[i]) := by
  induction c with
  | nil => exact ⟨[], isInvariantFactorChain_nil, ⟨.refl _⟩⟩
  | cons x cs ih =>
    rcases List.forall_mem_cons.mp hc_pos with ⟨hx_pos, hcs_pos⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hx_pos) with rfl | hx_gt
    · obtain ⟨d, hd, ⟨e_cs⟩⟩ := ih hcs_pos hc_chain.tail
      exact ⟨d, hd, ⟨(piConsAddEquiv 1 cs).trans (AddEquiv.uniqueProd.trans e_cs)⟩⟩
    · have : IsTrans ℕ (· ∣ ·) := ⟨fun _ _ _ ↦ Nat.dvd_trans⟩
      exact ⟨x :: cs, ⟨List.forall_mem_cons.mpr ⟨hx_gt, fun y hy ↦ lt_of_lt_of_le hx_gt
        (Nat.le_of_dvd (hcs_pos y hy) (hc_chain.rel_cons hy))⟩, hc_chain⟩, ⟨.refl _⟩⟩

private lemma ringEquivCongr_pi_apply {α : Type*} (w : α → ℕ) (f : ∀ a, ZMod (w a))
    {a b : α} (h : a = b) {m : ℕ} (hm : w a = m) (hm' : m = w b) :
    ZMod.ringEquivCongr hm' (ZMod.ringEquivCongr hm (f a)) = f b := by subst h; subst hm; simp

private theorem exists_invariantFactors_aux (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ d : List ℕ, IsInvariantFactorChain d ∧ Nonempty (G ≃+ ∀ i : Fin d.length, ZMod d[i]) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e₁⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let l : List ℕ := List.ofFn fun i : Fin (Fintype.card ι) ↦ n (σ.symm i)
  have hl_pos : ∀ x ∈ l, 0 < x := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact Nat.zero_lt_of_lt (hn (σ.symm i))
  have hget (i : Fin l.length) : n (σ.symm (Fin.cast List.length_ofFn i)) = l[i] := by simp [l]; rfl
  have hput (j : ι) : l[Fin.cast List.length_ofFn.symm (σ j)] = n j := by simp [l]
  have e₂ : G ≃+ ∀ i : Fin l.length, ZMod l[i] :=
    e₁.trans <| (DirectSum.addEquivProd _).trans
      { toFun := fun f i ↦ ZMod.ringEquivCongr (hget i) (f (σ.symm (Fin.cast List.length_ofFn i)))
        invFun := fun g j ↦ ZMod.ringEquivCongr (hput j) (g (Fin.cast List.length_ofFn.symm (σ j)))
        left_inv := fun f ↦ funext fun j ↦ ringEquivCongr_pi_apply n f (σ.symm_apply_apply j) _ _
        right_inv := fun g ↦ funext fun i ↦ ringEquivCongr_pi_apply (fun k : Fin l.length ↦ l[k]) g
          (Fin.ext (by simp [Equiv.apply_symm_apply])) _ _
        map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _ }
  obtain ⟨c, hc_pos, hc_chain, _, ⟨e₃⟩⟩ := exists_divisibility_chain l.length l rfl hl_pos
  obtain ⟨d, hd, ⟨e₄⟩⟩ := drop_ones_chain c hc_pos hc_chain
  exact ⟨d, hd, ⟨e₂.trans (e₃.trans e₄)⟩⟩

private lemma card_ker_nsmul_mul (g k : ℕ) [NeZero g] [NeZero k] :
    Nat.card (nsmulAddMonoidHom (α := ZMod (g * k)) g).ker = g := by
  have heq : (nsmulAddMonoidHom (α := ZMod (g * k)) g).ker ≃
      AddSubgroup.torsionBy (ZMod (g * k)) (g : ℤ) := Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Nat.card_congr heq, ← Nat.card_congr (TauCeti.zmodTorsionByEquiv g k).toEquiv, Nat.card_zmod]

private theorem card_ker_nsmulAddMonoidHom_zmod {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.card (nsmulAddMonoidHom (α := ZMod n) m).ker = Nat.gcd m n := by
  set g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hker_eq :
      (nsmulAddMonoidHom (α := ZMod n) m).ker = (nsmulAddMonoidHom (α := ZMod n) g).ker := by
    ext x; simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    refine ⟨fun hmx ↦ ?_, fun hgx ↦ ?_⟩
    · have hnx : n • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [← natCast_zsmul, Nat.gcd_eq_gcd_ab m n, add_zsmul, mul_comm (m : ℤ), mul_zsmul,
        mul_comm (n : ℤ), mul_zsmul, natCast_zsmul, natCast_zsmul, hmx, hnx, zsmul_zero,
        zsmul_zero, add_zero]
    · obtain ⟨q, hq⟩ := Nat.gcd_dvd_left m n
      change m = g * q at hq; rw [hq, mul_nsmul, hgx, smul_zero]
  rw [hker_eq]; have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right m n
  clear_value g; clear hker_eq hm; obtain ⟨k, rfl⟩ := hg_dvd_n
  have : NeZero g := ⟨hg_pos.ne'⟩; have : NeZero k := ⟨fun hk0 ↦ hn.ne' (by simp [hk0])⟩
  exact card_ker_nsmul_mul g k

private theorem prod_gcd_eq_card_ker_of_addEquiv {A : Type*} [AddCommGroup A] {d : List ℕ}
    (hd : ∀ x ∈ d, 0 < x) (e : A ≃+ ∀ i : Fin d.length, ZMod d[i]) {m : ℕ} (hm : 0 < m) :
    (∏ i : Fin d.length, Nat.gcd m d[i]) = Nat.card (nsmulAddMonoidHom (α := A) m).ker := by
  have hequiv : (nsmulAddMonoidHom (α := A) m).ker ≃
      ∀ i : Fin d.length, (nsmulAddMonoidHom (α := ZMod d[i]) m).ker :=
    { toFun := fun ⟨x, hx⟩ i ↦ ⟨e x i, by
        simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hx ⊢
        exact congrFun (by rw [← map_nsmul, hx, map_zero] : m • e x = 0) i⟩
      invFun := fun g ↦ ⟨e.symm fun i ↦ (g i).val, by
        simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← map_nsmul]
        have hg : m • (fun i : Fin d.length ↦ (g i).val) = 0 := funext fun i ↦ (g i).property
        rw [hg, map_zero]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun g ↦ funext fun i ↦ Subtype.ext (congrFun (e.apply_symm_apply _) i) }
  rw [Nat.card_congr hequiv, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    (card_ker_nsmulAddMonoidHom_zmod hm (hd d[i] (List.getElem_mem i.isLt))).symm

private lemma list_prod_map_gcd_eq_fin_prod : ∀ (d : List ℕ) (m : ℕ),
    (d.map (Nat.gcd m)).prod = ∏ i : Fin d.length, Nat.gcd m d[i]
  | [], _ => by simp
  | a :: rest, m => by
    rw [List.map_cons, List.prod_cons, list_prod_map_gcd_eq_fin_prod rest m]
    exact (Fin.prod_univ_succ fun i : Fin (rest.length + 1) ↦ Nat.gcd m (a :: rest)[i]).symm

private lemma list_map_gcd_eq_self : ∀ {d : List ℕ} {m : ℕ},
    (∀ x ∈ d, x ∣ m) → d.map (Nat.gcd m) = d
  | [], _, _ => rfl
  | a :: rest, _, h => by
    rcases List.forall_mem_cons.mp h with ⟨ha, hrest⟩
    rw [List.map_cons, Nat.gcd_eq_right ha, list_map_gcd_eq_self hrest]

private lemma list_prod_pos_of_pos : ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp
  | _ :: _, hl => Nat.mul_pos (List.forall_mem_cons.mp hl).1
      (list_prod_pos_of_pos (List.forall_mem_cons.mp hl).2)

private lemma list_prod_map_gcd_le_prod :
    ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → ∀ m : ℕ, (l.map (Nat.gcd m)).prod ≤ l.prod
  | [], _, _ => by simp
  | _ :: _, hl, m => Nat.mul_le_mul
      (Nat.le_of_dvd (List.forall_mem_cons.mp hl).1 (Nat.gcd_dvd_right m _))
      (list_prod_map_gcd_le_prod (List.forall_mem_cons.mp hl).2 m)

private lemma eq_nil_of_prod_eq_one {d : List ℕ} (hd : IsInvariantFactorChain d)
    (hprod : d.prod = 1) : d = [] := by
  rcases d with _ | ⟨x, xs⟩; · rfl
  exact absurd (Nat.le_of_dvd zero_lt_one (hprod ▸ List.dvd_prod List.mem_cons_self))
    (not_le_of_gt (hd.one_lt List.mem_cons_self))

private lemma last_dvd_of_prod_gcd_step {l l' : List ℕ} {a b : ℕ}
    (hd_dvd_a : ∀ x ∈ l ++ [a], x ∣ a) (hl'_pos : ∀ y ∈ l', 0 < y) (hb_pos : 0 < b)
    (hprod : (l ++ [a]).prod = (l' ++ [b]).prod)
    (ha_eval : ((l ++ [a]).map (Nat.gcd a)).prod = ((l' ++ [b]).map (Nat.gcd a)).prod) :
    b ∣ a := by
  rw [list_map_gcd_eq_self hd_dvd_a, hprod, List.prod_append, List.prod_singleton,
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at ha_eval
  refine Nat.gcd_eq_right_iff_dvd.mp (by_contra fun hne ↦ ?_)
  exact (lt_of_le_of_lt (Nat.mul_le_mul_right _ (list_prod_map_gcd_le_prod hl'_pos a))
    (Nat.mul_lt_mul_of_pos_left
      (lt_of_le_of_ne (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right a b)) hne)
      (list_prod_pos_of_pos hl'_pos))).ne ha_eval.symm

private theorem eq_of_forall_prod_gcd_eq {d d' : List ℕ}
    (hd : IsInvariantFactorChain d) (hd' : IsInvariantFactorChain d')
    (h : ∀ m : ℕ, 0 < m → (d.map (Nat.gcd m)).prod = (d'.map (Nat.gcd m)).prod) : d = d' := by
  induction d using List.reverseRecOn generalizing d' with
  | nil =>
    have h1 := h d'.prod (list_prod_pos_of_pos fun y hy ↦ hd'.pos hy)
    rw [List.map_nil, List.prod_nil, list_map_gcd_eq_self fun y hy ↦ List.dvd_prod hy] at h1
    exact (eq_nil_of_prod_eq_one hd' h1.symm).symm
  | append_singleton l a ih =>
    have ha_pos : 0 < a := hd.pos (by simp)
    have hd_ne : l ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil a [])
    have hd_dvd_a : ∀ x ∈ l ++ [a], x ∣ a := fun x hx ↦ by simpa using hd.dvd_getLast hd_ne hx
    rcases List.eq_nil_or_concat d' with rfl | ⟨l', b, rfl⟩
    · have h1 := h (l ++ [a]).prod (list_prod_pos_of_pos fun x hx ↦ hd.pos hx)
      rw [List.map_nil, List.prod_nil, list_map_gcd_eq_self fun x hx ↦ List.dvd_prod hx] at h1
      exact (hd_ne (eq_nil_of_prod_eq_one hd h1)).elim
    · rw [List.concat_eq_append] at hd' h ⊢
      have hb_pos : 0 < b := hd'.pos (by simp)
      have hd'_ne : l' ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil l' (List.cons_ne_nil b [])
      have hd'_dvd : ∀ y ∈ l' ++ [b], y ∣ b := fun y hy ↦ by simpa using hd'.dvd_getLast hd'_ne hy
      have hprod_eq : (l ++ [a]).prod = (l' ++ [b]).prod := by
        have h1 := h (a * b) (Nat.mul_pos ha_pos hb_pos)
        rwa [list_map_gcd_eq_self fun x hx ↦ dvd_mul_of_dvd_left (hd_dvd_a x hx) b,
          list_map_gcd_eq_self fun y hy ↦ dvd_mul_of_dvd_right (hd'_dvd y hy) a] at h1
      obtain rfl : a = b := Nat.dvd_antisymm
        (last_dvd_of_prod_gcd_step hd'_dvd (fun x hx ↦ hd.pos (List.mem_append_left [a] hx))
          ha_pos hprod_eq.symm (h b hb_pos).symm)
        (last_dvd_of_prod_gcd_step hd_dvd_a (fun y hy ↦ hd'.pos (List.mem_append_left [b] hy))
          hb_pos hprod_eq (h a ha_pos))
      rw [ih (by simpa using hd.dropLast) (by simpa using hd'.dropLast) fun m hm ↦ by
        have h1 := h m hm
        simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at h1
        exact Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left a hm) h1]

section ExplicitGroup

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- **Existence and Uniqueness of Canonical Invariant Factors**: every finite additive abelian
group $G$ admits a unique invariant-factor chain $d = [d_1, \dots, d_r]$ such that
$G \simeq_+ \prod_{i=1}^r \mathbb{Z}/d_i\mathbb{Z}$. -/
theorem existsUnique_invariantFactors :
    ∃! d : List ℕ, IsInvariantFactorChain d ∧ Nonempty (G ≃+ ∀ i : Fin d.length, ZMod d[i]) := by
  obtain ⟨d, hd, ⟨ed⟩⟩ := exists_invariantFactors_aux G
  refine ⟨d, ⟨hd, ⟨ed⟩⟩, fun d' ⟨hd', ⟨ed'⟩⟩ ↦ eq_of_forall_prod_gcd_eq hd' hd fun m hm ↦ ?_⟩
  rw [list_prod_map_gcd_eq_fin_prod, list_prod_map_gcd_eq_fin_prod,
    prod_gcd_eq_card_ker_of_addEquiv (fun _ hx ↦ hd'.pos hx) ed' hm,
    prod_gcd_eq_card_ker_of_addEquiv (fun _ hx ↦ hd.pos hx) ed hm]

/-- The canonical invariant-factor chain $[d_1, \dots, d_r]$ ($1 < d_1 \mid \cdots \mid d_r$)
of a finite additive abelian group $G$. -/
noncomputable def invariantFactors : List ℕ := (existsUnique_invariantFactors G).choose

/-- Definitional unfolding of `AddCommGroup.invariantFactors`. -/
theorem invariantFactors_def : invariantFactors G = (existsUnique_invariantFactors G).choose := by
  rfl

/-- The invariant factors of $G$ form an invariant-factor chain. -/
theorem isInvariantFactorChain_invariantFactors : IsInvariantFactorChain (invariantFactors G) :=
  (existsUnique_invariantFactors G).choose_spec.1.1

/-- Every finite additive abelian group $G$ is additively isomorphic to the product of cyclic
groups indexed by `AddCommGroup.invariantFactors G`. -/
theorem nonempty_addEquiv_invariantFactors :
    Nonempty (G ≃+ ∀ i : Fin (invariantFactors G).length, ZMod (invariantFactors G)[i]) :=
  (existsUnique_invariantFactors G).choose_spec.1.2

/-- For every $m > 0$, $|G[m]| = \prod_i \gcd(m, d_i)$. -/
theorem prod_gcd_invariantFactors_eq_card_ker_nsmul {m : ℕ} (hm : 0 < m) :
    (∏ i : Fin (invariantFactors G).length, Nat.gcd m (invariantFactors G)[i]) =
      Nat.card (nsmulAddMonoidHom (α := G) m).ker := by
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
  exact prod_gcd_eq_card_ker_of_addEquiv
    (fun _ hx ↦ (isInvariantFactorChain_invariantFactors G).pos hx) e hm

end ExplicitGroup

section ImplicitGroup

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]

/-- Characterization of `AddCommGroup.invariantFactors G` by the chain property and isomorphism. -/
theorem invariantFactors_eq_iff {d : List ℕ} :
    invariantFactors G = d ↔
      IsInvariantFactorChain d ∧ Nonempty (G ≃+ ∀ i : Fin d.length, ZMod d[i]) :=
  ⟨fun h ↦ h ▸ ⟨isInvariantFactorChain_invariantFactors G, nonempty_addEquiv_invariantFactors G⟩,
    fun h ↦ ((existsUnique_invariantFactors G).choose_spec.2 d h).symm⟩

/-- Isomorphic finite additive abelian groups have identical invariant-factor chains. -/
theorem invariantFactors_congr (e : G ≃+ H) : invariantFactors G = invariantFactors H := by
  obtain ⟨eH⟩ := nonempty_addEquiv_invariantFactors H
  exact invariantFactors_eq_iff.mpr ⟨isInvariantFactorChain_invariantFactors H, ⟨e.trans eH⟩⟩

/-- Two finite additive abelian groups are isomorphic iff their invariant-factor chains agree. -/
theorem nonempty_addEquiv_iff_invariantFactors_eq :
    Nonempty (G ≃+ H) ↔ invariantFactors G = invariantFactors H := by
  refine ⟨fun ⟨e⟩ ↦ invariantFactors_congr e, fun h ↦ ?_⟩
  obtain ⟨eG⟩ := nonempty_addEquiv_invariantFactors G
  obtain ⟨eH⟩ := ((invariantFactors_eq_iff (G := H)).mp h.symm).2
  exact ⟨eG.trans eH.symm⟩

end ImplicitGroup

/-! ### Order, exponent, cyclicity, and minimal generator rank -/

private lemma getLastD_eq_getLast_of_ne_nil {l : List ℕ} (hne : l ≠ []) (d : ℕ) :
    l.getLastD d = l.getLast hne := by
  rcases l with _ | ⟨_, _⟩; · exact (hne rfl).elim
  rw [List.getLastD_cons, ← List.getLast_eq_getLastD hne]

private lemma isAddCyclic_of_length_le_one {G : Type*} [AddCommGroup G] {d : List ℕ}
    (hd : d.length ≤ 1) (e : G ≃+ ∀ i : Fin d.length, ZMod d[i]) : IsAddCyclic G := by
  rcases d with _ | ⟨a, _ | ⟨_, _⟩⟩
  · exact e.isAddCyclic.mpr inferInstance
  · exact (e.trans ((piConsAddEquiv a []).trans AddEquiv.prodUnique)).isAddCyclic.mpr inferInstance
  · simp at hd

private theorem rank_pi_zmod_prime_ge (p r : ℕ) [NeZero p] (hp : p.Prime) :
    r ≤ AddGroup.rank (Fin r → ZMod p) := by
  classical
  obtain ⟨S, hScard, hScl⟩ := AddGroup.rank_spec (Fin r → ZMod p)
  let Φ : (S → ZMod p) →+ (Fin r → ZMod p) :=
    { toFun := fun c ↦ ∑ s : S, c s • s.val, map_zero' := by simp
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib] }
  have hS_sub : (S : Set (Fin r → ZMod p)) ⊆ Φ.range := fun v hv ↦ by
    let s₀ : S := ⟨v, hv⟩
    refine ⟨Pi.single (M := fun _ : S ↦ ZMod p) s₀ 1, ?_⟩
    change ∑ s : S, Pi.single (M := fun _ : S ↦ ZMod p) s₀ (1 : ZMod p) s • s.val = v
    rw [Fintype.sum_eq_single s₀ fun s hs ↦ by simp [hs]]; simp [s₀]
  have htop : (⊤ : AddSubgroup (Fin r → ZMod p)) ≤ Φ.range :=
    hScl ▸ (AddSubgroup.closure_le Φ.range).mpr hS_sub
  have hcard := Nat.card_le_card_of_surjective Φ (AddMonoidHom.range_eq_top.mp (top_unique htop))
  have hScard_nat : Nat.card S = S.card := by simp
  simp only [Nat.card_fun, Nat.card_zmod, Nat.card_fin, hScard_nat, hScard] at hcard
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard

/-- The product of the canonical invariant factors of $G$ equals $|G|$. -/
@[simp]
theorem prod_invariantFactors (G : Type*) [AddCommGroup G] [Finite G] :
    (invariantFactors G).prod = Nat.card G := by
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
  have hd := isInvariantFactorChain_invariantFactors G
  rw [Nat.card_congr e.toEquiv, Nat.card_pi, ← Fin.prod_univ_getElem (invariantFactors G)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : NeZero (invariantFactors G)[i] := ⟨(hd.pos (List.getElem_mem i.isLt)).ne'⟩
  rw [Nat.card_zmod, Fin.getElem_fin]

/-- When `invariantFactors G ≠ []`, the last invariant factor equals `AddMonoid.exponent G`. -/
theorem getLast_invariantFactors_eq_exponent {G : Type*} [AddCommGroup G] [Finite G]
    (hne : invariantFactors G ≠ []) :
    (invariantFactors G).getLast hne = AddMonoid.exponent G := by
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
  have hd := isInvariantFactorChain_invariantFactors G
  rw [AddMonoid.exponent_eq_of_addEquiv e, AddMonoid.exponent_pi]
  apply Nat.dvd_antisymm
  · let ilast : Fin (invariantFactors G).length :=
      ⟨(invariantFactors G).length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one⟩
    have hlast : (invariantFactors G).getLast hne = (invariantFactors G)[ilast] :=
      List.getLast_eq_getElem hne
    rw [hlast, ← ZMod.exponent (invariantFactors G)[ilast]]
    exact Finset.dvd_lcm (Finset.mem_univ ilast)
  · refine Finset.lcm_dvd fun i _ ↦ ?_
    rw [ZMod.exponent]; exact hd.dvd_getLast hne (List.getElem_mem i.isLt)

/-- The invariant-factor chain of $G$ is empty if and only if $G$ is trivial. -/
@[simp]
theorem invariantFactors_eq_nil_iff {G : Type*} [AddCommGroup G] [Finite G] :
    invariantFactors G = [] ↔ Subsingleton G :=
  ⟨fun h ↦ (Nat.card_eq_one_iff_unique.mp (by rw [← prod_invariantFactors G, h, List.prod_nil])).1,
    fun _ ↦ invariantFactors_eq_iff.mpr ⟨isInvariantFactorChain_nil, ⟨{
      toFun := fun _ ↦ default, invFun := fun _ ↦ 0
      left_inv := fun x ↦ Subsingleton.elim _ x, right_inv := fun f ↦ Subsingleton.elim _ f
      map_add' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩⟩

section LawsExplicit

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- For every finite additive abelian group $G$, `(invariantFactors G).getLastD 1` equals
`AddMonoid.exponent G`. -/
theorem getLastD_invariantFactors_eq_exponent :
    (invariantFactors G).getLastD 1 = AddMonoid.exponent G := by
  by_cases hne : invariantFactors G = []
  · have : Subsingleton G := invariantFactors_eq_nil_iff.mp hne
    rw [hne, List.getLastD_nil, AddMonoid.exp_eq_one_of_subsingleton]
  · rw [getLastD_eq_getLast_of_ne_nil hne, getLast_invariantFactors_eq_exponent hne]

/-- The minimal number of generators `AddGroup.rank G` equals `(invariantFactors G).length`. -/
theorem rank_eq_length_invariantFactors : AddGroup.rank G = (invariantFactors G).length := by
  classical
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
  have hd := isInvariantFactorChain_invariantFactors G
  set d := invariantFactors G; set r := d.length
  have : ∀ i : Fin r, NeZero d[i] := fun i ↦ ⟨(hd.pos (List.getElem_mem i.isLt)).ne'⟩
  rw [AddGroup.rank_congr e]; apply le_antisymm
  · let S : Finset (∀ i : Fin r, ZMod d[i]) :=
      Finset.univ.image fun i : Fin r ↦ Pi.single (M := fun j : Fin r ↦ ZMod d[j]) i 1
    have hcl : AddSubgroup.closure (S : Set (∀ i : Fin r, ZMod d[i])) = ⊤ := by
      rw [eq_top_iff]; intro f _; rw [← Finset.univ_sum_single f]
      refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (f i)
      have hsingle : Pi.single (M := fun j : Fin r ↦ ZMod d[j]) i (f i) =
          k • Pi.single (M := fun j : Fin r ↦ ZMod d[j]) i 1 := by
        ext j; by_cases hij : j = i
        · subst hij; simp [← hk]
        · simp [hij]
      rw [hsingle]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) k
    exact (AddGroup.rank_le hcl).trans (Finset.card_image_le.trans (by simp [r]))
  · rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · exact hr0 ▸ Nat.zero_le _
    · let p := Nat.minFac d[0]
      have hp : p.Prime := Nat.minFac_prime (ne_of_gt (hd.one_lt (List.getElem_mem hr_pos)))
      have : NeZero p := ⟨hp.ne_zero⟩
      have hp_dvd : ∀ i : Fin r, p ∣ d[i] := fun i ↦ dvd_trans (Nat.minFac_dvd d[0])
        (hd.dvd_of_le (i := ⟨0, hr_pos⟩) (j := i) (Fin.mk_le_mk.mpr (Nat.zero_le _)))
      let π : (∀ i : Fin r, ZMod d[i]) →+ (Fin r → ZMod p) :=
        { toFun := fun f i ↦ ZMod.castHom (hp_dvd i) (ZMod p) (f i)
          map_zero' := funext fun i ↦ map_zero (ZMod.castHom (hp_dvd i) (ZMod p))
          map_add' := fun f g ↦ funext fun i ↦ map_add _ (f i) (g i) }
      have hπ_surj : Function.Surjective π := fun v ↦
        ⟨fun i ↦ (ZMod.castHom_surjective (hp_dvd i) (v i)).choose,
          funext fun i ↦ (ZMod.castHom_surjective (hp_dvd i) (v i)).choose_spec⟩
      exact (rank_pi_zmod_prime_ge p r hp).trans (AddGroup.rank_le_of_surjective π hπ_surj)

end LawsExplicit

section LawsImplicit

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- A finite additive abelian group $G$ is cyclic iff `(invariantFactors G).length ≤ 1`. -/
theorem isAddCyclic_iff_length_invariantFactors_le_one :
    IsAddCyclic G ↔ (invariantFactors G).length ≤ 1 := by
  refine ⟨fun hcyc ↦ ?_, fun hle ↦ ?_⟩
  · have hexp : (invariantFactors G).getLastD 1 = (invariantFactors G).prod := by
      rw [getLastD_invariantFactors_eq_exponent G, prod_invariantFactors G,
        IsAddCyclic.exponent_eq_card]
    have hd := isInvariantFactorChain_invariantFactors G
    by_contra hgt; push Not at hgt
    rcases List.eq_nil_or_concat (invariantFactors G) with hnil | ⟨init, last, hinit⟩
    · simp [hnil] at hgt
    rw [List.concat_eq_append] at hinit
    have hne : invariantFactors G ≠ [] :=
      hinit ▸ List.append_ne_nil_of_right_ne_nil init (List.cons_ne_nil last [])
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil init (fun h0 ↦ by simp [hinit, h0] at hgt)
    have hinit_gt1 : 1 < init.prod := lt_of_lt_of_le
      (hd.one_lt (hinit ▸ List.mem_append_left [last] hx))
      (Nat.le_of_dvd (list_prod_pos_of_pos fun y hy ↦ hd.pos (hinit ▸ List.mem_append_left _ hy))
        (List.dvd_prod hx))
    have hlast_eq : (invariantFactors G).getLast hne = last := by simp [hinit]
    rw [getLastD_eq_getLast_of_ne_nil hne, hlast_eq, hinit, List.prod_append,
      List.prod_singleton] at hexp
    exact (show last < init.prod * last by
      simpa using Nat.mul_lt_mul_of_pos_right hinit_gt1 (hd.pos (hinit ▸ by simp))).ne hexp
  · obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
    exact isAddCyclic_of_length_le_one hle e

/-- A nontrivial finite additive abelian group $G$ is cyclic iff
`invariantFactors G = [Nat.card G]`. -/
theorem isAddCyclic_iff_invariantFactors_eq_singleton_card [Nontrivial G] :
    IsAddCyclic G ↔ invariantFactors G = [Nat.card G] := by
  refine ⟨fun hcyc ↦ ?_, fun h ↦ isAddCyclic_iff_length_invariantFactors_le_one.mpr (by simp [h])⟩
  have hle := isAddCyclic_iff_length_invariantFactors_le_one.mp hcyc
  have hne : invariantFactors G ≠ [] := mt invariantFactors_eq_nil_iff.mp (not_subsingleton G)
  rcases hp : invariantFactors G with _ | ⟨a, _ | ⟨_, _⟩⟩
  · exact (hne hp).elim
  · have hprod := prod_invariantFactors G; rw [hp, List.prod_singleton] at hprod; rw [hprod]
  · simp [hp] at hle

/-- Every nontrivial finite cyclic additive group $G$ has `invariantFactors G = [Nat.card G]`. -/
theorem invariantFactors_eq_singleton_card_of_isAddCyclic [IsAddCyclic G] [Nontrivial G] :
    invariantFactors G = [Nat.card G] :=
  isAddCyclic_iff_invariantFactors_eq_singleton_card.mp inferInstance

end LawsImplicit

/-- For every natural number $n > 1$, `invariantFactors (ZMod n) = [n]`. -/
@[simp]
theorem invariantFactors_zmod {n : ℕ} [Finite (ZMod n)] (hn : 1 < n) :
    invariantFactors (ZMod n) = [n] := by
  have : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn.ne'
  rw [invariantFactors_eq_singleton_card_of_isAddCyclic, Nat.card_zmod]

/-! ### Concrete invariant-factor evaluations -/

/-- When $\gcd(a, b) > 1$, `invariantFactors (ZMod a × ZMod b) = [Nat.gcd a b, Nat.lcm a b]`. -/
theorem invariantFactors_zmod_prod_zmod_of_one_lt_gcd {a b : ℕ}
    [Finite (ZMod a)] [Finite (ZMod b)] (hg : 1 < Nat.gcd a b) :
    invariantFactors (ZMod a × ZMod b) = [Nat.gcd a b, Nat.lcm a b] := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact not_finite (ZMod 0)
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact not_finite (ZMod 0)
  have hg_dvd_ℓ : Nat.gcd a b ∣ Nat.lcm a b :=
    dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)
  have hchain : IsInvariantFactorChain [Nat.gcd a b, Nat.lcm a b] := by
    rw [isInvariantFactorChain_cons_cons_iff, isInvariantFactorChain_singleton_iff]
    exact ⟨hg, hg_dvd_ℓ, lt_of_lt_of_le hg (Nat.le_of_dvd (Nat.lcm_pos ha_pos hb_pos) hg_dvd_ℓ)⟩
  refine invariantFactors_eq_iff.mpr ⟨hchain, ⟨(ZMod.prodGcdLcmAddEquiv a b).trans ?_⟩⟩
  exact ((AddEquiv.refl (ZMod (Nat.gcd a b))).prodCongr
    ((piConsAddEquiv (Nat.lcm a b) []).trans AddEquiv.prodUnique).symm).trans
      (piConsAddEquiv (Nat.gcd a b) [Nat.lcm a b]).symm

/-- Concrete evaluation $d(\mathbb{Z}/6\mathbb{Z}) = [6]$. -/
theorem invariantFactors_zmod_six : invariantFactors (ZMod 6) = [6] :=
  invariantFactors_zmod (by decide)

/-- Concrete evaluation $d(\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}) = [2, 12]$. -/
theorem invariantFactors_zmod_four_prod_zmod_six :
    invariantFactors (ZMod 4 × ZMod 6) = [2, 12] :=
  invariantFactors_zmod_prod_zmod_of_one_lt_gcd (by decide)

/-- Concrete evaluation $d(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}) = [2, 6]$. -/
theorem invariantFactors_zmod_two_prod_zmod_six :
    invariantFactors (ZMod 2 × ZMod 6) = [2, 6] :=
  invariantFactors_zmod_prod_zmod_of_one_lt_gcd (by decide)

/-- Non-isomorphism witness: $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z} \not\simeq_+
\mathbb{Z}/12\mathbb{Z}$ despite equal order $12$. -/
theorem isEmpty_zmod_two_prod_zmod_six_addEquiv_zmod_twelve :
    IsEmpty ((ZMod 2 × ZMod 6) ≃+ ZMod 12) :=
  ⟨fun e ↦ by
    have h := invariantFactors_congr e
    simp [invariantFactors_zmod_two_prod_zmod_six, invariantFactors_zmod (by decide : 1 < 12)] at h⟩

end AddCommGroup

namespace CommGroup

/-! ### Multiplicative finite abelian counterparts -/

private def mulEquivPiMultiplicativeEquiv (G : Type*) [CommGroup G] (d : List ℕ) :
    (G ≃* ∀ i : Fin d.length, Multiplicative (ZMod d[i])) ≃
      (Additive G ≃+ ∀ i : Fin d.length, ZMod d[i]) where
  toFun e := (MulEquiv.toAdditive e).trans
    (MulEquiv.piMultiplicative fun i : Fin d.length ↦ ZMod d[i]).symm.toAdditiveLeft
  invFun e := (MulEquiv.toAdditive.symm e).trans
    (MulEquiv.piMultiplicative fun i : Fin d.length ↦ ZMod d[i])
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext _ _; rfl

private lemma rank_additive_eq (G : Type*) [Group G] [Group.FG G] :
    AddGroup.rank (Additive G) = Group.rank G := by
  classical
  apply le_antisymm
  · obtain ⟨S, hScard, hScl⟩ := Group.rank_spec G
    let S' : Finset (Additive G) := S.map Additive.ofMul.toEmbedding
    have hpre : Additive.toMul ⁻¹' (S : Set G) = (S' : Set (Additive G)) := by ext x; simp [S']
    have hcl : AddSubgroup.closure (S' : Set (Additive G)) = ⊤ := by
      rw [← hpre, ← Subgroup.toAddSubgroup_closure, hScl, OrderIso.map_top]
    exact (AddGroup.rank_le hcl).trans (by simp [S', hScard])
  · obtain ⟨S', hS'card, hS'cl⟩ := AddGroup.rank_spec (Additive G)
    let S : Finset G := S'.map Additive.toMul.toEmbedding
    have hpre : Additive.toMul ⁻¹' (S : Set G) = (S' : Set (Additive G)) := by ext x; simp [S]
    have hcl : Subgroup.closure (S : Set G) = ⊤ :=
      Subgroup.toAddSubgroup.injective (by rw [Subgroup.toAddSubgroup_closure, hpre, hS'cl]; rfl)
    exact (Group.rank_le hcl).trans (by simp [S, hS'card])

section ExplicitGroup

variable (G : Type*) [CommGroup G] [Finite G]

/-- The canonical invariant-factor chain $[d_1, \dots, d_r]$ ($1 < d_1 \mid \cdots \mid d_r$)
of a finite multiplicative commutative group $G$. -/
noncomputable def invariantFactors : List ℕ := AddCommGroup.invariantFactors (Additive G)

/-- Definitional unfolding of `CommGroup.invariantFactors`. -/
theorem invariantFactors_def : invariantFactors G = AddCommGroup.invariantFactors (Additive G) := by
  rfl

/-- Every finite commutative group $G$ admits a unique invariant-factor chain $d$ with
$G \simeq_* \prod_i \mathrm{Multiplicative}(\mathbb{Z}/d_i\mathbb{Z})$. -/
theorem existsUnique_invariantFactors :
    ∃! d : List ℕ, AddCommGroup.IsInvariantFactorChain d ∧
      Nonempty (G ≃* ∀ i : Fin d.length, Multiplicative (ZMod d[i])) := by
  obtain ⟨d, ⟨hd, ⟨ed⟩⟩, huniq⟩ := AddCommGroup.existsUnique_invariantFactors (Additive G)
  exact ⟨d, ⟨hd, ⟨(mulEquivPiMultiplicativeEquiv G d).symm ed⟩⟩, fun d' ⟨hd', ⟨ed'⟩⟩ ↦
    huniq d' ⟨hd', ⟨mulEquivPiMultiplicativeEquiv G d' ed'⟩⟩⟩

/-- The canonical invariant factors of a finite commutative group form an invariant-factor chain. -/
theorem isInvariantFactorChain_invariantFactors :
    AddCommGroup.IsInvariantFactorChain (invariantFactors G) :=
  AddCommGroup.isInvariantFactorChain_invariantFactors (Additive G)

/-- Every finite commutative group $G$ is multiplicatively isomorphic to the cyclic product
indexed by `CommGroup.invariantFactors G`. -/
theorem nonempty_mulEquiv_invariantFactors :
    Nonempty (G ≃* ∀ i : Fin (invariantFactors G).length,
      Multiplicative (ZMod (invariantFactors G)[i])) :=
  (AddCommGroup.nonempty_addEquiv_invariantFactors (Additive G)).map
    (mulEquivPiMultiplicativeEquiv G (invariantFactors G)).symm

/-- The product of the canonical invariant factors of $G$ equals $|G|$. -/
@[simp]
theorem prod_invariantFactors : (invariantFactors G).prod = Nat.card G := by
  rw [invariantFactors_def, AddCommGroup.prod_invariantFactors, Nat.card_congr Additive.toMul]

/-- For every finite commutative group $G$, `(invariantFactors G).getLastD 1` equals
`Monoid.exponent G`. -/
theorem getLastD_invariantFactors_eq_exponent :
    (invariantFactors G).getLastD 1 = Monoid.exponent G := by
  rw [invariantFactors_def, AddCommGroup.getLastD_invariantFactors_eq_exponent,
    AddMonoid.exponent_additive]

/-- The minimal number of generators `Group.rank G` equals `(invariantFactors G).length`. -/
theorem rank_eq_length_invariantFactors : Group.rank G = (invariantFactors G).length := by
  rw [← rank_additive_eq G, invariantFactors_def, AddCommGroup.rank_eq_length_invariantFactors]

end ExplicitGroup

section ImplicitGroup

variable {G H : Type*} [CommGroup G] [CommGroup H] [Finite G] [Finite H]

/-- Characterization of `CommGroup.invariantFactors G` by the chain property and isomorphism. -/
theorem invariantFactors_eq_iff {d : List ℕ} :
    invariantFactors G = d ↔ AddCommGroup.IsInvariantFactorChain d ∧
      Nonempty (G ≃* ∀ i : Fin d.length, Multiplicative (ZMod d[i])) := by
  rw [invariantFactors_def, AddCommGroup.invariantFactors_eq_iff,
    (mulEquivPiMultiplicativeEquiv G d).nonempty_congr]

/-- Multiplicatively isomorphic finite commutative groups have identical invariant-factor chains. -/
theorem invariantFactors_congr (e : G ≃* H) : invariantFactors G = invariantFactors H :=
  AddCommGroup.invariantFactors_congr (MulEquiv.toAdditive e)

/-- Two finite commutative groups are isomorphic iff their invariant-factor chains agree. -/
theorem nonempty_mulEquiv_iff_invariantFactors_eq :
    Nonempty (G ≃* H) ↔ invariantFactors G = invariantFactors H := by
  refine ⟨fun ⟨e⟩ ↦ invariantFactors_congr e, fun h ↦ ?_⟩
  obtain ⟨eG⟩ := nonempty_mulEquiv_invariantFactors G
  obtain ⟨eH⟩ := ((invariantFactors_eq_iff (G := H)).mp h.symm).2
  exact ⟨eG.trans eH.symm⟩

/-- The invariant-factor chain of $G$ is empty if and only if $G$ is trivial. -/
@[simp]
theorem invariantFactors_eq_nil_iff : invariantFactors G = [] ↔ Subsingleton G := by
  rw [invariantFactors_def, AddCommGroup.invariantFactors_eq_nil_iff,
    Additive.toMul.subsingleton_congr]

/-- When `invariantFactors G ≠ []`, the last invariant factor equals `Monoid.exponent G`. -/
theorem getLast_invariantFactors_eq_exponent (hne : invariantFactors G ≠ []) :
    (invariantFactors G).getLast hne = Monoid.exponent G := by
  simpa [invariantFactors_def] using
    AddCommGroup.getLast_invariantFactors_eq_exponent (G := Additive G) hne

/-- A finite commutative group $G$ is cyclic iff `(invariantFactors G).length ≤ 1`. -/
theorem isCyclic_iff_length_invariantFactors_le_one :
    IsCyclic G ↔ (invariantFactors G).length ≤ 1 := by
  rw [← isAddCyclic_additive_iff, AddCommGroup.isAddCyclic_iff_length_invariantFactors_le_one,
    invariantFactors_def]

/-- A nontrivial finite commutative group $G$ is cyclic iff `invariantFactors G = [Nat.card G]`. -/
theorem isCyclic_iff_invariantFactors_eq_singleton_card [Nontrivial G] :
    IsCyclic G ↔ invariantFactors G = [Nat.card G] := by
  rw [← isAddCyclic_additive_iff, AddCommGroup.isAddCyclic_iff_invariantFactors_eq_singleton_card,
    invariantFactors_def, Nat.card_congr Additive.toMul]

/-- Every nontrivial finite cyclic commutative group $G$ has `invariantFactors G = [Nat.card G]`. -/
theorem invariantFactors_eq_singleton_card_of_isCyclic [IsCyclic G] [Nontrivial G] :
    invariantFactors G = [Nat.card G] :=
  isCyclic_iff_invariantFactors_eq_singleton_card.mp inferInstance

end ImplicitGroup

end CommGroup

end
