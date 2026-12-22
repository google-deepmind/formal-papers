module

public import PaperLib.GroupTheory.Commutator.RelativeProbability
public import PaperLib.GroupTheory.Nilpotent.LowerCentralQuotient
public import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.Commutator.ThreeSubgroups

/-!
# Isoclinism and $n$-Isoclinism of Groups

This module develops the central-series commutator congruences underlying Philip Hall's
isoclinism and Bioch--Hekster's $n$-isoclinism of groups, together with the canonical equivalence
relation API and the classical non-isomorphic isoclinic witness pair $Q_8$ and $D_8$.

## Main definitions

- `QuotientGroup.iteratedCommMap`: the well-defined $n$-fold left-normed commutator map
  $(G / Z_n(G))^{n + 1} \to \gamma_n(G)$ induced by congruence modulo $Z_n(G)$.
- `Group.Isoclinism` and `Group.IsIsoclinic`: Hall's isoclinism between groups $G$ and $H$.
- `Group.NIsoclinism` and `Group.IsNIsoclinic`: Bioch--Hekster's $n$-isoclinism between $G$ and
  $H$ for any $n : \mathbb{N}$.
- `Group.isoclinismEquivNIsoclinismOne`: the canonical equivalence between `Group.Isoclinism G H`
  and `Group.NIsoclinism 1 G H`.

## Main results

- `Subgroup.mem_upperCentralSeries_iff_leftIteratedComm`: characterization of membership in
  $Z_n(G)$ via vanishing of $n$-fold left-normed commutators.
- `Subgroup.inf_upperCentralSeries_le_upperCentralSeries`: monotonicity of the upper central
  series under passage to subgroups.
- `Group.leftIteratedComm_congr_upperCentralSeries` and
  `Group.iteratedElemCommutator_congr_upperCentralSeries`: invariance of $n$-fold iterated
  commutators modulo $Z_n(G)$.
- `Subgroup.lowerCentralSeries_eq_closure_leftIteratedComm`,
  `Subgroup.iteratedCommutator_const_top_eq_closure`, and
  `Subgroup.iteratedCommutator_const_self_eq_lowerCentralSeries`: closure characterizations of
  lower central and iterated commutator subgroups.
- `Group.isIsoclinic_iff_isNIsoclinic_one`, `Group.isIsoclinic_of_isMulCommutative`, and
  `Group.isNIsoclinic_of_nilpotencyClass_le`.
- `Group.isIsoclinic_quaternionTwo_dihedralFour` and
  `Group.not_nonempty_mulEquiv_quaternionTwo_dihedralFour`: the classical non-isomorphic
  isoclinic witness `QuaternionGroup 2` and `DihedralGroup 4`.

All proofs use only standard Lean axioms.

## References

* Ahmad Erfanian, Rashid Rezaei, Francesco G. Russo, *Relative n-isoclinism classes and relative
  n-th nilpotency degree of finite groups*, arXiv:1003.2306 (2010) (source licensed under CC BY
  3.0).
-/

public section

open scoped commutatorElement

universe u v w

/-! ### Central Series and Iterated Commutator Congruences -/

namespace Group

variable {G : Type u} [Group G]

/-- Shifting a leading entry of a left-normed iterated commutator into the first bracket. -/
theorem leftIteratedComm_succ_cons :
    ∀ (n : ℕ) (x : G) (f : Fin (n + 1) → G),
      leftIteratedComm (n + 1) (Fin.cons x f) =
        leftIteratedComm n (Fin.cons ⁅x, f 0⁆ (Fin.tail f))
  | 0, x, f => by
      simp [leftIteratedComm_one, leftIteratedComm_zero]
  | n + 1, x, f => by
      rw [leftIteratedComm_succ]
      have hinit :
          Fin.init (Fin.cons (α := fun _ ↦ G) x f) =
            Fin.cons (α := fun _ ↦ G) x (Fin.init f) := by
        ext i
        cases i using Fin.cases with
        | zero => simp [Fin.init]
        | succ j => simp [Fin.init]
      have hlast : Fin.cons (α := fun _ ↦ G) x f (Fin.last (n + 2)) = f (Fin.last (n + 1)) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      have hlast' :
          Fin.cons (α := fun _ ↦ G) ⁅x, f 0⁆ (Fin.tail f) (Fin.last (n + 1)) =
            f (Fin.last (n + 1)) := by
        rw [← Fin.succ_last, Fin.cons_succ]
        rfl
      rw [hinit, hlast, leftIteratedComm_succ_cons n x (Fin.init f)]
      rw [leftIteratedComm_succ, hlast']
      congr 2
      ext i
      cases i using Fin.cases with
      | zero => simp [Fin.init]
      | succ j => simp [Fin.init, Fin.tail]

/-- Rewriting `iteratedElemCommutator` as a `leftIteratedComm` via `Fin.snoc`. -/
theorem iteratedElemCommutator_eq_leftIteratedComm_snoc :
    ∀ (n : ℕ) (f : Fin n → G) (x : G),
      iteratedElemCommutator n f x = leftIteratedComm n (Fin.snoc f x)
  | 0, f, x => by
      simp [iteratedElemCommutator_zero, leftIteratedComm_zero, Fin.snoc]
  | n + 1, f, x => by
      rw [iteratedElemCommutator_succ, leftIteratedComm_snoc]

end Group

namespace Subgroup

variable {G : Type u} [Group G]

/-- An element lies in the $n$-th upper central series subgroup `Subgroup.upperCentralSeries G n`
if and only if every $n$-fold left-normed commutator beginning with it is trivial. -/
theorem mem_upperCentralSeries_iff_leftIteratedComm :
    ∀ (n : ℕ) (x : G),
      x ∈ Subgroup.upperCentralSeries G n ↔
        ∀ f : Fin n → G, Group.leftIteratedComm n (Fin.cons x f) = 1
  | 0, x => by
      simp [Subgroup.upperCentralSeries_zero, Group.leftIteratedComm_zero]
  | n + 1, x => by
      rw [Subgroup.mem_upperCentralSeries_succ_iff]
      constructor
      · intro hx f
        rw [Group.leftIteratedComm_succ_cons]
        exact (mem_upperCentralSeries_iff_leftIteratedComm n ⁅x, f 0⁆).mp (hx (f 0)) (Fin.tail f)
      · intro hx y
        rw [mem_upperCentralSeries_iff_leftIteratedComm]
        intro g
        have h := hx (Fin.cons y g)
        rw [Group.leftIteratedComm_succ_cons] at h
        simpa using h

/-- Intersecting `Subgroup.upperCentralSeries G n` with a subgroup `H` lands inside
`Subgroup.upperCentralSeries H n`. -/
theorem inf_upperCentralSeries_le_upperCentralSeries (H : Subgroup G) (n : ℕ) :
    (Subgroup.upperCentralSeries G n).subgroupOf H ≤ Subgroup.upperCentralSeries H n := by
  intro x hx
  rw [Subgroup.mem_subgroupOf, mem_upperCentralSeries_iff_leftIteratedComm] at hx
  rw [mem_upperCentralSeries_iff_leftIteratedComm]
  intro f
  apply H.subtype_injective
  rw [MonoidHom.map_leftIteratedComm, map_one]
  convert hx (fun i ↦ (f i : G)) using 2
  ext i
  cases i using Fin.cases <;> simp

/-- Ambient form of `Subgroup.inf_upperCentralSeries_le_upperCentralSeries`. -/
theorem inf_upperCentralSeries_le_map_upperCentralSeries (H : Subgroup G) (n : ℕ) :
    H ⊓ Subgroup.upperCentralSeries G n ≤ (Subgroup.upperCentralSeries H n).map H.subtype := by
  intro x ⟨hxH, hxZ⟩
  refine ⟨⟨x, hxH⟩, ?_, rfl⟩
  exact inf_upperCentralSeries_le_upperCentralSeries H n hxZ

/-- A group isomorphism maps `Subgroup.upperCentralSeries G n` onto
`Subgroup.upperCentralSeries H n`. -/
theorem map_upperCentralSeries_mulEquiv {H : Type v} [Group H] (e : G ≃* H) (n : ℕ) :
    (Subgroup.upperCentralSeries G n).map (e : G →* H) = Subgroup.upperCentralSeries H n := by
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_upperCentralSeries_iff_leftIteratedComm] at hx ⊢
    intro f
    have h := hx (fun i ↦ e.symm (f i))
    have hmap := congrArg e h
    rw [MonoidHom.map_leftIteratedComm, map_one] at hmap
    convert hmap using 2
    ext i
    cases i using Fin.cases <;> simp
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_upperCentralSeries_iff_leftIteratedComm] at hy ⊢
    intro f
    have h := hy (fun i ↦ e (f i))
    have hmap := congrArg e.symm h
    rw [MonoidHom.map_leftIteratedComm, map_one] at hmap
    convert hmap using 2
    ext i
    cases i using Fin.cases <;> simp

end Subgroup

namespace Group

variable {G : Type u} [Group G]

/-- Commutator identity `⁅a * u, y⁆ = (a * ⁅u, y⁆ * a⁻¹) * ⁅a, y⁆`. -/
private lemma commutatorElement_mul_left_eq (a u y : G) :
    ⁅a * u, y⁆ = (a * ⁅u, y⁆ * a⁻¹) * ⁅a, y⁆ := by
  simp [commutatorElement_def, mul_assoc]

/-- Commutator identity `⁅a, y * v⁆ = ⁅a, y⁆ * (y * ⁅a, v⁆ * y⁻¹)`. -/
private lemma commutatorElement_mul_right_eq (a y v : G) :
    ⁅a, y * v⁆ = ⁅a, y⁆ * (y * ⁅a, v⁆ * y⁻¹) := by
  simp [commutatorElement_def, mul_assoc]

/-- Inductive partial congruence: changing each entry of a `k`-fold left-normed commutator modulo
`Z_n(G)` (for `k ≤ n`) preserves the result modulo `Z_{n - k}(G)`. -/
private lemma leftIteratedComm_congr_upperCentralSeries_aux (n : ℕ) :
    ∀ (k : ℕ), k ≤ n →
      ∀ {f g : Fin (k + 1) → G},
        (∀ i, (f i : G ⧸ Subgroup.upperCentralSeries G n) =
          (g i : G ⧸ Subgroup.upperCentralSeries G n)) →
        ((leftIteratedComm k f : G) : G ⧸ Subgroup.upperCentralSeries G (n - k)) =
          ((leftIteratedComm k g : G) : G ⧸ Subgroup.upperCentralSeries G (n - k))
  | 0, _, f, g, h => by
      simpa [leftIteratedComm_zero] using h 0
  | k + 1, hk, f, g, h => by
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have ih := leftIteratedComm_congr_upperCentralSeries_aux n k hk_le
        (f := Fin.init f) (g := Fin.init g) (fun i ↦ h i.castSucc)
      set a := leftIteratedComm k (Fin.init f)
      set b := leftIteratedComm k (Fin.init g)
      set x := f (Fin.last (k + 1))
      set y := g (Fin.last (k + 1))
      rw [leftIteratedComm_succ, leftIteratedComm_succ]
      change ((⁅a, x⁆ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) =
        ((⁅b, y⁆ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1)))
      have ha_mem : a ∈ (⊤ : Subgroup G).lowerCentralSeries k :=
        leftIteratedComm_mem_lowerCentralSeries k (Fin.init f)
      have hx_rel : y⁻¹ * x ∈ Subgroup.upperCentralSeries G n :=
        QuotientGroup.eq.mp (h (Fin.last (k + 1))).symm
      have hab_rel : b⁻¹ * a ∈ Subgroup.upperCentralSeries G (n - k) :=
        QuotientGroup.eq.mp ih.symm
      set v := y⁻¹ * x
      set u := b⁻¹ * a
      have hx_eq : x = y * v := by simp [v]
      have ha_eq : a = b * u := by simp [u]
      have hN1 : ⁅a, v⁆ ∈ Subgroup.upperCentralSeries G (n - (k + 1)) := by
        apply Subgroup.commutator_lowerCentralSeries_upperCentralSeries_le G k n
        exact Subgroup.commutator_mem_commutator ha_mem hx_rel
      have hN2 : ⁅u, y⁆ ∈ Subgroup.upperCentralSeries G (n - (k + 1)) := by
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        rw [hnk, Subgroup.mem_upperCentralSeries_succ_iff] at hab_rel
        exact hab_rel y
      have hconj1 : y * ⁅a, v⁆ * y⁻¹ ∈ Subgroup.upperCentralSeries G (n - (k + 1)) :=
        (inferInstance : (Subgroup.upperCentralSeries G (n - (k + 1))).Normal).conj_mem _ hN1 y
      have hconj2 : b * ⁅u, y⁆ * b⁻¹ ∈ Subgroup.upperCentralSeries G (n - (k + 1)) :=
        (inferInstance : (Subgroup.upperCentralSeries G (n - (k + 1))).Normal).conj_mem _ hN2 b
      have hq1 : ((y * ⁅a, v⁆ * y⁻¹ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hconj1
      have hq2 : ((b * ⁅u, y⁆ * b⁻¹ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hconj2
      calc
        ((⁅a, x⁆ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1)))
            = ((⁅a, y * v⁆ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) := by
                rw [hx_eq]
        _ = ((⁅a, y⁆ * (y * ⁅a, v⁆ * y⁻¹) : G) :
              G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) := by
                rw [commutatorElement_mul_right_eq]
        _ = ((⁅a, y⁆ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) *
              ((y * ⁅a, v⁆ * y⁻¹ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) := by
                rw [QuotientGroup.mk_mul]
        _ = ((⁅a, y⁆ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) := by
                rw [hq1, mul_one]
        _ = ((⁅b * u, y⁆ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) := by
                rw [ha_eq]
        _ = (((b * ⁅u, y⁆ * b⁻¹) * ⁅b, y⁆ : G) :
              G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) := by
                rw [commutatorElement_mul_left_eq]
        _ = ((b * ⁅u, y⁆ * b⁻¹ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) *
              ((⁅b, y⁆ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) := by
                rw [QuotientGroup.mk_mul]
        _ = ((⁅b, y⁆ : G) : G ⧸ Subgroup.upperCentralSeries G (n - (k + 1))) := by
                rw [hq2, one_mul]

/-- An $n$-fold left-normed commutator depends only on the cosets of its arguments modulo
`Subgroup.upperCentralSeries G n`. -/
theorem leftIteratedComm_congr_upperCentralSeries (n : ℕ) {f g : Fin (n + 1) → G}
    (h : ∀ i, (f i : G ⧸ Subgroup.upperCentralSeries G n) =
      (g i : G ⧸ Subgroup.upperCentralSeries G n)) :
    leftIteratedComm n f = leftIteratedComm n g := by
  have hq := leftIteratedComm_congr_upperCentralSeries_aux n n le_rfl h
  rw [Nat.sub_self] at hq
  have hmem := QuotientGroup.eq.mp hq
  rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hmem
  exact eq_of_inv_mul_eq_one hmem

/-- `Group.iteratedElemCommutator` of length `n` depends only on the cosets of its arguments
modulo `Subgroup.upperCentralSeries G n`. -/
theorem iteratedElemCommutator_congr_upperCentralSeries (n : ℕ) {f f' : Fin n → G} {x x' : G}
    (hf : ∀ i, (f i : G ⧸ Subgroup.upperCentralSeries G n) =
      (f' i : G ⧸ Subgroup.upperCentralSeries G n))
    (hx : (x : G ⧸ Subgroup.upperCentralSeries G n) =
      (x' : G ⧸ Subgroup.upperCentralSeries G n)) :
    iteratedElemCommutator n f x = iteratedElemCommutator n f' x' := by
  rw [iteratedElemCommutator_eq_leftIteratedComm_snoc,
    iteratedElemCommutator_eq_leftIteratedComm_snoc]
  apply leftIteratedComm_congr_upperCentralSeries n
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hx
  | cast j => simpa using hf j

end Group

namespace Subgroup

variable {G : Type u} [Group G]

/-- Commutator identity `⁅x⁻¹, m⁆ = x⁻¹ * ⁅x, m⁆⁻¹ * x`. -/
private lemma commutatorElement_inv_left_eq (x m : G) :
    ⁅x⁻¹, m⁆ = x⁻¹ * ⁅x, m⁆⁻¹ * x := by
  simp [commutatorElement_def, mul_assoc]

/-- If `H` normalizes `K` and `S ⊆ H` has all commutators `[s, m]` in `K` for `m ∈ M`, then
`⁅Subgroup.closure S, M⁆ ≤ K`. -/
private lemma commutator_closure_le_of_le_normalizer {H M K : Subgroup G} {S : Set G}
    (hHK : H ≤ Subgroup.normalizer (K : Set G)) (hSH : S ⊆ (H : Set G))
    (hSM : ∀ s ∈ S, ∀ m ∈ M, ⁅s, m⁆ ∈ K) :
    ⁅Subgroup.closure S, M⁆ ≤ K := by
  let A : Subgroup G :=
    { carrier := {x : G | x ∈ H ∧ ∀ m ∈ M, ⁅x, m⁆ ∈ K}
      one_mem' := ⟨H.one_mem, fun m _ ↦ by simp⟩
      mul_mem' := by
        rintro x y ⟨hxH, hx⟩ ⟨hyH, hy⟩
        refine ⟨H.mul_mem hxH hyH, fun m hm ↦ ?_⟩
        rw [show ⁅x * y, m⁆ = (x * ⁅y, m⁆ * x⁻¹) * ⁅x, m⁆ by
          simp [commutatorElement_def, mul_assoc]]
        refine K.mul_mem ?_ (hx m hm)
        exact (Subgroup.mem_normalizer_iff.mp (hHK hxH) ⁅y, m⁆).mp (hy m hm)
      inv_mem' := by
        rintro x ⟨hxH, hx⟩
        refine ⟨H.inv_mem hxH, fun m hm ↦ ?_⟩
        rw [commutatorElement_inv_left_eq]
        have hinv : ⁅x, m⁆⁻¹ ∈ K := K.inv_mem (hx m hm)
        have hmem := (Subgroup.mem_normalizer_iff.mp (hHK (H.inv_mem hxH)) ⁅x, m⁆⁻¹).mp hinv
        simpa [mul_assoc] using hmem }
  have hcl : Subgroup.closure S ≤ A := (Subgroup.closure_le A).mpr fun s hs ↦ ⟨hSH hs, hSM s hs⟩
  rw [Subgroup.commutator_le]
  intro x hx m hm
  exact (hcl hx).2 m hm

/-- The $n$-th lower central series subgroup of `H` is generated by all $n$-fold left-normed
commutators of elements of `H`. -/
theorem lowerCentralSeries_eq_closure_leftIteratedComm (H : Subgroup G) :
    ∀ n : ℕ,
      H.lowerCentralSeries n =
        Subgroup.closure
          {x : G | ∃ f : Fin (n + 1) → H, x = Group.leftIteratedComm n (fun i ↦ (f i : G))}
  | 0 => by
      rw [Subgroup.lowerCentralSeries_zero]
      apply le_antisymm
      · intro x hx
        exact Subgroup.subset_closure ⟨fun _ ↦ ⟨x, hx⟩, by simp [Group.leftIteratedComm_zero]⟩
      · rw [Subgroup.closure_le]
        rintro x ⟨f, rfl⟩
        simp [Group.leftIteratedComm_zero]
  | n + 1 => by
      set S : Set G :=
        {x : G | ∃ f : Fin (n + 2) → H, x = Group.leftIteratedComm (n + 1) (fun i ↦ (f i : G))}
      set K : Subgroup G := Subgroup.closure S
      apply le_antisymm
      · rw [Subgroup.lowerCentralSeries_succ,
          lowerCentralSeries_eq_closure_leftIteratedComm H n]
        have hHK : H ≤ Subgroup.normalizer (K : Set G) := by
          intro h hh
          rw [Subgroup.mem_normalizer_iff]
          intro g
          suffices ∀ a ∈ H, ∀ b ∈ K, a * b * a⁻¹ ∈ K by
            constructor
            · intro hg
              exact this h hh g hg
            · intro hhg
              have := this h⁻¹ (H.inv_mem hh) (h * g * h⁻¹) hhg
              simpa [mul_assoc] using this
          intro a ha b hb
          refine Subgroup.closure_induction (p := fun b _ ↦ a * b * a⁻¹ ∈ K) ?_ ?_ ?_ ?_ hb
          · rintro _ ⟨f, rfl⟩
            have hconj :=
              MonoidHom.map_leftIteratedComm (MulAut.conj a) (n + 1) (fun i ↦ (f i : G))
            simp only [MulAut.conj_apply] at hconj
            rw [hconj]
            exact Subgroup.subset_closure
              ⟨fun i ↦ ⟨a * (f i : G) * a⁻¹, H.mul_mem (H.mul_mem ha (f i).property)
                  (H.inv_mem ha)⟩,
                rfl⟩
          · simp
          · intro x y _ _ hx hy
            have : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
            rw [this]
            exact K.mul_mem hx hy
          · intro x _ hx
            have : a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
            rw [this]
            exact K.inv_mem hx
        apply commutator_closure_le_of_le_normalizer hHK
        · rintro _ ⟨f, rfl⟩
          have hmem : Group.leftIteratedComm n (fun i ↦ (f i : G)) ∈
              Subgroup.leftIteratedComm n (fun _ ↦ H) :=
            Group.leftIteratedComm_mem_leftIteratedComm fun i ↦ (f i).property
          rw [Subgroup.leftIteratedComm_const_eq_lowerCentralSeries] at hmem
          exact Subgroup.lowerCentralSeries_le_self H n hmem
        · rintro _ ⟨f, rfl⟩ m hm
          let g : Fin (n + 2) → H := Fin.snoc f ⟨m, hm⟩
          have hsnoc : ⁅Group.leftIteratedComm n (fun i ↦ (f i : G)), m⁆ =
              Group.leftIteratedComm (n + 1) (fun i ↦ (g i : G)) := by
            rw [← Group.leftIteratedComm_snoc]
            congr 1
            ext i
            cases i using Fin.lastCases <;> simp [g]
          rw [hsnoc]
          exact Subgroup.subset_closure ⟨g, rfl⟩
      · rw [Subgroup.closure_le]
        rintro _ ⟨f, rfl⟩
        rw [← Subgroup.leftIteratedComm_const_eq_lowerCentralSeries]
        exact Group.leftIteratedComm_mem_leftIteratedComm fun i ↦ (f i).property

/-- The iterated commutator `[H, ..., H, ⊤]` of length `n` is generated by all `n`-fold
iterated element commutators with `n` entries from `H` and final entry in `G`. -/
theorem iteratedCommutator_const_top_eq_closure (H : Subgroup G) :
    ∀ n : ℕ,
      Subgroup.iteratedCommutator n (fun _ ↦ H) (⊤ : Subgroup G) =
        Subgroup.closure
          {x : G | ∃ (f : Fin n → H) (g : G),
            x = Group.iteratedElemCommutator n (fun i ↦ (f i : G)) g}
  | 0 => by
      rw [Subgroup.iteratedCommutator_zero]
      apply le_antisymm
      · intro x _
        exact Subgroup.subset_closure ⟨Fin.elim0, x, by simp [Group.iteratedElemCommutator_zero]⟩
      · exact le_top
  | n + 1 => by
      set S : Set G :=
        {x : G | ∃ (f : Fin (n + 1) → H) (g : G),
          x = Group.iteratedElemCommutator (n + 1) (fun i ↦ (f i : G)) g}
      set K : Subgroup G := Subgroup.closure S
      apply le_antisymm
      · rw [Subgroup.iteratedCommutator_succ,
          Subgroup.leftIteratedComm_const_eq_lowerCentralSeries,
          lowerCentralSeries_eq_closure_leftIteratedComm H n]
        have hHK : H ≤ Subgroup.normalizer (K : Set G) := by
          intro h hh
          rw [Subgroup.mem_normalizer_iff]
          intro g
          suffices ∀ a ∈ H, ∀ b ∈ K, a * b * a⁻¹ ∈ K by
            constructor
            · intro hg
              exact this h hh g hg
            · intro hhg
              have := this h⁻¹ (H.inv_mem hh) (h * g * h⁻¹) hhg
              simpa [mul_assoc] using this
          intro a ha b hb
          refine Subgroup.closure_induction (p := fun b _ ↦ a * b * a⁻¹ ∈ K) ?_ ?_ ?_ ?_ hb
          · rintro _ ⟨f, y, rfl⟩
            have hconj :=
              MonoidHom.map_iteratedElemCommutator (MulAut.conj a) (n + 1)
                (fun i ↦ (f i : G)) y
            simp only [MulAut.conj_apply] at hconj
            rw [hconj]
            exact Subgroup.subset_closure
              ⟨fun i ↦ ⟨a * (f i : G) * a⁻¹, H.mul_mem (H.mul_mem ha (f i).property)
                  (H.inv_mem ha)⟩,
                a * y * a⁻¹, rfl⟩
          · simp
          · intro x y _ _ hx hy
            have : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
            rw [this]
            exact K.mul_mem hx hy
          · intro x _ hx
            have : a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
            rw [this]
            exact K.inv_mem hx
        apply commutator_closure_le_of_le_normalizer hHK
        · rintro _ ⟨f, rfl⟩
          have hmem : Group.leftIteratedComm n (fun i ↦ (f i : G)) ∈
              Subgroup.leftIteratedComm n (fun _ ↦ H) :=
            Group.leftIteratedComm_mem_leftIteratedComm fun i ↦ (f i).property
          rw [Subgroup.leftIteratedComm_const_eq_lowerCentralSeries] at hmem
          exact Subgroup.lowerCentralSeries_le_self H n hmem
        · rintro _ ⟨f, rfl⟩ g _
          rw [← Group.iteratedElemCommutator_succ]
          exact Subgroup.subset_closure ⟨f, g, rfl⟩
      · rw [Subgroup.closure_le]
        rintro _ ⟨f, g, rfl⟩
        exact Group.iteratedElemCommutator_mem_iteratedCommutator
          (fun i ↦ (f i).property) (Subgroup.mem_top g)

/-- The $n$-fold iterated commutator `[H, ..., H, H]` equals `H.lowerCentralSeries n`. -/
theorem iteratedCommutator_const_self_eq_lowerCentralSeries (H : Subgroup G) :
    ∀ n : ℕ, Subgroup.iteratedCommutator n (fun _ ↦ H) H = H.lowerCentralSeries n
  | 0 => by
      simp [Subgroup.iteratedCommutator_zero, Subgroup.lowerCentralSeries_zero]
  | n + 1 => by
      rw [Subgroup.iteratedCommutator_succ,
        Subgroup.leftIteratedComm_const_eq_lowerCentralSeries,
        Subgroup.lowerCentralSeries_succ]

end Subgroup

/-! ### The Induced Iterated Commutator Map on Upper Central Quotients -/

namespace QuotientGroup

/-- The well-defined $n$-fold left-normed commutator map
`(Fin (n + 1) → G ⧸ Subgroup.upperCentralSeries G n) → ↥((⊤ : Subgroup G).lowerCentralSeries n)`.
-/
noncomputable def iteratedCommMap (G : Type u) [Group G] (n : ℕ) :
    (Fin (n + 1) → G ⧸ Subgroup.upperCentralSeries G n) →
      ↥((⊤ : Subgroup G).lowerCentralSeries n) :=
  fun f ↦
    ⟨Group.leftIteratedComm n (fun i ↦ Quotient.out (f i)),
      Group.leftIteratedComm_mem_lowerCentralSeries n _⟩

/-- Definitional unfolding of `QuotientGroup.iteratedCommMap`. -/
theorem iteratedCommMap_def (G : Type u) [Group G] (n : ℕ) :
    iteratedCommMap G n = fun f ↦
      ⟨Group.leftIteratedComm n (fun i ↦ Quotient.out (f i)),
        Group.leftIteratedComm_mem_lowerCentralSeries n _⟩ := by
  rfl

variable {G : Type u} [Group G]

/-- Evaluating `QuotientGroup.iteratedCommMap` on a tuple of coset projections. -/
@[simp]
theorem iteratedCommMap_mk (n : ℕ) (g : Fin (n + 1) → G) :
    iteratedCommMap G n (fun i ↦ (g i : G ⧸ Subgroup.upperCentralSeries G n)) =
      ⟨Group.leftIteratedComm n g, Group.leftIteratedComm_mem_lowerCentralSeries n g⟩ := by
  ext
  rw [iteratedCommMap_def]
  exact Group.leftIteratedComm_congr_upperCentralSeries n fun i ↦ Quotient.out_eq _

/-- Coercion to `G` of `QuotientGroup.iteratedCommMap` evaluated on coset projections. -/
theorem coe_iteratedCommMap_mk (n : ℕ) (g : Fin (n + 1) → G) :
    (iteratedCommMap G n (fun i ↦ (g i : G ⧸ Subgroup.upperCentralSeries G n)) : G) =
      Group.leftIteratedComm n g := by
  rw [iteratedCommMap_mk]

end QuotientGroup

/-! ### Hall's Isoclinism and Bioch--Hekster's $n$-Isoclinism -/

namespace Group

/-- An isoclinism between groups `G` and `H` in the sense of Philip Hall: isomorphisms
`G ⧸ Z(G) ≃* H ⧸ Z(H)` and `[G, G] ≃* [H, H]` intertwining the central commutator maps. -/
@[ext]
structure Isoclinism (G : Type u) (H : Type v) [Group G] [Group H] where
  /-- Isomorphism between central quotients. -/
  quotCenterEquiv : G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H
  /-- Isomorphism between commutator subgroups. -/
  commutatorEquiv : ↥(_root_.commutator G) ≃* ↥(_root_.commutator H)
  /-- Compatibility with the commutator map induced on central quotients. -/
  comm_diag :
    ∀ u v : G ⧸ Subgroup.center G,
      (commutatorEquiv
        ⟨QuotientGroup.centralCommutator le_rfl (u, v),
          QuotientGroup.centralCommutator_mem_commutator le_rfl (u, v)⟩ : H) =
        QuotientGroup.centralCommutator le_rfl (quotCenterEquiv u, quotCenterEquiv v)

/-- Two groups `G` and `H` are isoclinic if there exists an `Isoclinism G H`. -/
def IsIsoclinic (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  Nonempty (Isoclinism G H)

/-- Definitional unfolding of `Group.IsIsoclinic`. -/
theorem isIsoclinic_def (G : Type u) (H : Type v) [Group G] [Group H] :
    IsIsoclinic G H = Nonempty (Isoclinism G H) := by
  rfl

/-- Characterization of `Group.IsIsoclinic` as nonemptiness of `Group.Isoclinism`. -/
@[simp]
theorem isIsoclinic_iff (G : Type u) (H : Type v) [Group G] [Group H] :
    IsIsoclinic G H ↔ Nonempty (Isoclinism G H) := by
  rfl

/-- An $n$-isoclinism between groups `G` and `H` in the sense of Bioch and Hekster: isomorphisms
`G ⧸ Z_n(G) ≃* H ⧸ Z_n(H)` and `γ_n(G) ≃* γ_n(H)` intertwining the $n$-fold iterated commutator
maps. -/
@[ext]
structure NIsoclinism (n : ℕ) (G : Type u) (H : Type v) [Group G] [Group H] where
  /-- Isomorphism between $n$-th upper central quotients. -/
  quotUpperEquiv : G ⧸ Subgroup.upperCentralSeries G n ≃* H ⧸ Subgroup.upperCentralSeries H n
  /-- Isomorphism between $n$-th lower central series subgroups. -/
  lowerCentralEquiv :
    ↥((⊤ : Subgroup G).lowerCentralSeries n) ≃* ↥((⊤ : Subgroup H).lowerCentralSeries n)
  /-- Compatibility with the $n$-fold iterated commutator maps. -/
  comm_diag :
    ∀ f : Fin (n + 1) → G ⧸ Subgroup.upperCentralSeries G n,
      lowerCentralEquiv (QuotientGroup.iteratedCommMap G n f) =
        QuotientGroup.iteratedCommMap H n (fun i ↦ quotUpperEquiv (f i))

/-- Two groups `G` and `H` are $n$-isoclinic if there exists an `NIsoclinism n G H`. -/
def IsNIsoclinic (n : ℕ) (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  Nonempty (NIsoclinism n G H)

/-- Definitional unfolding of `Group.IsNIsoclinic`. -/
theorem isNIsoclinic_def (n : ℕ) (G : Type u) (H : Type v) [Group G] [Group H] :
    IsNIsoclinic n G H = Nonempty (NIsoclinism n G H) := by
  rfl

/-- Characterization of `Group.IsNIsoclinic` as nonemptiness of `Group.NIsoclinism`. -/
@[simp]
theorem isNIsoclinic_iff (n : ℕ) (G : Type u) (H : Type v) [Group G] [Group H] :
    IsNIsoclinic n G H ↔ Nonempty (NIsoclinism n G H) := by
  rfl

namespace Isoclinism

/-- Identity isoclinism on a group `G`. -/
def refl (G : Type u) [Group G] : Isoclinism G G where
  quotCenterEquiv := MulEquiv.refl _
  commutatorEquiv := MulEquiv.refl _
  comm_diag _ _ := rfl

/-- The central-quotient component of `Isoclinism.refl` is the identity isomorphism. -/
@[simp]
theorem refl_quotCenterEquiv (G : Type u) [Group G] :
    (refl G).quotCenterEquiv = MulEquiv.refl _ := by
  rfl

/-- The commutator-subgroup component of `Isoclinism.refl` is the identity isomorphism. -/
@[simp]
theorem refl_commutatorEquiv (G : Type u) [Group G] :
    (refl G).commutatorEquiv = MulEquiv.refl _ := by
  rfl

variable {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

/-- Elementwise action of `Isoclinism.commutatorEquiv` on a commutator `⁅x, y⁆`. -/
theorem coe_commutatorEquiv_commutatorElement (e : Isoclinism G H) (x y : G) (x' y' : H)
    (hx : e.quotCenterEquiv (x : G ⧸ Subgroup.center G) = (x' : H ⧸ Subgroup.center H))
    (hy : e.quotCenterEquiv (y : G ⧸ Subgroup.center G) = (y' : H ⧸ Subgroup.center H)) :
    (e.commutatorEquiv
      ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : H) =
      ⁅x', y'⁆ := by
  have h := e.comm_diag (x : G ⧸ Subgroup.center G) (y : G ⧸ Subgroup.center G)
  rw [hx, hy] at h
  simpa only [QuotientGroup.centralCommutator_mk] using h

/-- Inverse of an isoclinism. -/
def symm (e : Isoclinism G H) : Isoclinism H G where
  quotCenterEquiv := e.quotCenterEquiv.symm
  commutatorEquiv := e.commutatorEquiv.symm
  comm_diag u v := by
    have h := e.comm_diag (e.quotCenterEquiv.symm u) (e.quotCenterEquiv.symm v)
    simp only [MulEquiv.apply_symm_apply] at h
    have hsub :
        e.commutatorEquiv
            ⟨QuotientGroup.centralCommutator le_rfl
                (e.quotCenterEquiv.symm u, e.quotCenterEquiv.symm v),
              QuotientGroup.centralCommutator_mem_commutator le_rfl _⟩ =
          ⟨QuotientGroup.centralCommutator le_rfl (u, v),
            QuotientGroup.centralCommutator_mem_commutator le_rfl (u, v)⟩ :=
      Subtype.ext h
    have hinv := congrArg e.commutatorEquiv.symm hsub
    simp only [MulEquiv.symm_apply_apply] at hinv
    exact congrArg Subtype.val hinv.symm

/-- The central-quotient component of `Isoclinism.symm` is the inverse isomorphism. -/
@[simp]
theorem symm_quotCenterEquiv (e : Isoclinism G H) :
    e.symm.quotCenterEquiv = e.quotCenterEquiv.symm := by
  rfl

/-- The commutator-subgroup component of `Isoclinism.symm` is the inverse isomorphism. -/
@[simp]
theorem symm_commutatorEquiv (e : Isoclinism G H) :
    e.symm.commutatorEquiv = e.commutatorEquiv.symm := by
  rfl

/-- Composition of two isoclinisms. -/
def trans (e₁ : Isoclinism G H) (e₂ : Isoclinism H K) : Isoclinism G K where
  quotCenterEquiv := e₁.quotCenterEquiv.trans e₂.quotCenterEquiv
  commutatorEquiv := e₁.commutatorEquiv.trans e₂.commutatorEquiv
  comm_diag u v := by
    have h1 :
        e₁.commutatorEquiv
            ⟨QuotientGroup.centralCommutator le_rfl (u, v),
              QuotientGroup.centralCommutator_mem_commutator le_rfl (u, v)⟩ =
          ⟨QuotientGroup.centralCommutator le_rfl (e₁.quotCenterEquiv u, e₁.quotCenterEquiv v),
            QuotientGroup.centralCommutator_mem_commutator le_rfl _⟩ :=
      Subtype.ext (e₁.comm_diag u v)
    simp only [MulEquiv.trans_apply, h1]
    exact e₂.comm_diag (e₁.quotCenterEquiv u) (e₁.quotCenterEquiv v)

/-- The central-quotient component of `Isoclinism.trans` is the composite isomorphism. -/
@[simp]
theorem trans_quotCenterEquiv (e₁ : Isoclinism G H) (e₂ : Isoclinism H K) :
    (e₁.trans e₂).quotCenterEquiv = e₁.quotCenterEquiv.trans e₂.quotCenterEquiv := by
  rfl

/-- The commutator-subgroup component of `Isoclinism.trans` is the composite isomorphism. -/
@[simp]
theorem trans_commutatorEquiv (e₁ : Isoclinism G H) (e₂ : Isoclinism H K) :
    (e₁.trans e₂).commutatorEquiv = e₁.commutatorEquiv.trans e₂.commutatorEquiv := by
  rfl

/-- Every group isomorphism induces an isoclinism. -/
def ofMulEquiv (e : G ≃* H) : Isoclinism G H where
  quotCenterEquiv :=
    QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e (by
      rw [← Subgroup.upperCentralSeries_one, ← Subgroup.upperCentralSeries_one]
      exact Subgroup.map_upperCentralSeries_mulEquiv e 1)
  commutatorEquiv :=
    (e.subgroupMap (_root_.commutator G)).trans
      (MulEquiv.subgroupCongr (by
        rw [← Subgroup.top_lowerCentralSeries_one, ← Subgroup.top_lowerCentralSeries_one]
        exact Subgroup.map_top_lowerCentralSeries_of_surjective e.surjective 1))
  comm_diag u v := by
    refine QuotientGroup.induction_on u fun x ↦ ?_
    refine QuotientGroup.induction_on v fun y ↦ ?_
    simp [QuotientGroup.centralCommutator_mk, map_commutatorElement]

end Isoclinism

namespace IsIsoclinic

/-- Reflexivity of `Group.IsIsoclinic`. -/
theorem refl (G : Type u) [Group G] : IsIsoclinic G G :=
  ⟨Isoclinism.refl G⟩

variable {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

/-- Symmetry of `Group.IsIsoclinic`. -/
theorem symm (h : IsIsoclinic G H) : IsIsoclinic H G :=
  h.map Isoclinism.symm

/-- Transitivity of `Group.IsIsoclinic`. -/
theorem trans (h₁ : IsIsoclinic G H) (h₂ : IsIsoclinic H K) : IsIsoclinic G K :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- Isomorphic groups are isoclinic. -/
theorem of_mulEquiv (e : G ≃* H) : IsIsoclinic G H :=
  ⟨Isoclinism.ofMulEquiv e⟩

end IsIsoclinic

namespace NIsoclinism

/-- Identity $n$-isoclinism on a group `G`. -/
def refl (n : ℕ) (G : Type u) [Group G] : NIsoclinism n G G where
  quotUpperEquiv := MulEquiv.refl _
  lowerCentralEquiv := MulEquiv.refl _
  comm_diag _ := rfl

/-- The upper-central-quotient component of `NIsoclinism.refl` is the identity isomorphism. -/
@[simp]
theorem refl_quotUpperEquiv (n : ℕ) (G : Type u) [Group G] :
    (refl n G).quotUpperEquiv = MulEquiv.refl _ := by
  rfl

/-- The lower-central-series component of `NIsoclinism.refl` is the identity isomorphism. -/
@[simp]
theorem refl_lowerCentralEquiv (n : ℕ) (G : Type u) [Group G] :
    (refl n G).lowerCentralEquiv = MulEquiv.refl _ := by
  rfl

variable {n : ℕ} {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

/-- Elementwise action of `NIsoclinism.lowerCentralEquiv` on an $n$-fold left-normed commutator. -/
theorem coe_lowerCentralEquiv_leftIteratedComm (e : NIsoclinism n G H)
    (f : Fin (n + 1) → G) (g : Fin (n + 1) → H)
    (hf : ∀ i,
      e.quotUpperEquiv (f i : G ⧸ Subgroup.upperCentralSeries G n) =
        (g i : H ⧸ Subgroup.upperCentralSeries H n)) :
    (e.lowerCentralEquiv
      ⟨Group.leftIteratedComm n f, Group.leftIteratedComm_mem_lowerCentralSeries n f⟩ : H) =
      Group.leftIteratedComm n g := by
  have h := congrArg Subtype.val
    (e.comm_diag (fun i ↦ (f i : G ⧸ Subgroup.upperCentralSeries G n)))
  rw [QuotientGroup.iteratedCommMap_mk] at h
  have hfun : (fun i ↦ e.quotUpperEquiv (f i : G ⧸ Subgroup.upperCentralSeries G n)) =
      (fun i ↦ (g i : H ⧸ Subgroup.upperCentralSeries H n)) := funext hf
  rw [hfun, QuotientGroup.coe_iteratedCommMap_mk] at h
  exact h

/-- Inverse of an $n$-isoclinism. -/
def symm (e : NIsoclinism n G H) : NIsoclinism n H G where
  quotUpperEquiv := e.quotUpperEquiv.symm
  lowerCentralEquiv := e.lowerCentralEquiv.symm
  comm_diag f := by
    have h := e.comm_diag (fun i ↦ e.quotUpperEquiv.symm (f i))
    simp only [MulEquiv.apply_symm_apply] at h
    have hinv := congrArg e.lowerCentralEquiv.symm h
    simp only [MulEquiv.symm_apply_apply] at hinv
    exact hinv.symm

/-- The upper-central-quotient component of `NIsoclinism.symm` is the inverse isomorphism. -/
@[simp]
theorem symm_quotUpperEquiv (e : NIsoclinism n G H) :
    e.symm.quotUpperEquiv = e.quotUpperEquiv.symm := by
  rfl

/-- The lower-central-series component of `NIsoclinism.symm` is the inverse isomorphism. -/
@[simp]
theorem symm_lowerCentralEquiv (e : NIsoclinism n G H) :
    e.symm.lowerCentralEquiv = e.lowerCentralEquiv.symm := by
  rfl

/-- Composition of two $n$-isoclinisms. -/
def trans (e₁ : NIsoclinism n G H) (e₂ : NIsoclinism n H K) : NIsoclinism n G K where
  quotUpperEquiv := e₁.quotUpperEquiv.trans e₂.quotUpperEquiv
  lowerCentralEquiv := e₁.lowerCentralEquiv.trans e₂.lowerCentralEquiv
  comm_diag f := by
    simp only [MulEquiv.trans_apply, e₁.comm_diag]
    exact e₂.comm_diag (fun i ↦ e₁.quotUpperEquiv (f i))

/-- The upper-central-quotient component of `NIsoclinism.trans` is the composite isomorphism. -/
@[simp]
theorem trans_quotUpperEquiv (e₁ : NIsoclinism n G H) (e₂ : NIsoclinism n H K) :
    (e₁.trans e₂).quotUpperEquiv = e₁.quotUpperEquiv.trans e₂.quotUpperEquiv := by
  rfl

/-- The lower-central-series component of `NIsoclinism.trans` is the composite isomorphism. -/
@[simp]
theorem trans_lowerCentralEquiv (e₁ : NIsoclinism n G H) (e₂ : NIsoclinism n H K) :
    (e₁.trans e₂).lowerCentralEquiv = e₁.lowerCentralEquiv.trans e₂.lowerCentralEquiv := by
  rfl

/-- Every group isomorphism induces an $n$-isoclinism for every `n : ℕ`. -/
def ofMulEquiv (n : ℕ) (e : G ≃* H) : NIsoclinism n G H where
  quotUpperEquiv :=
    QuotientGroup.congr (Subgroup.upperCentralSeries G n) (Subgroup.upperCentralSeries H n) e
      (Subgroup.map_upperCentralSeries_mulEquiv e n)
  lowerCentralEquiv :=
    (e.subgroupMap ((⊤ : Subgroup G).lowerCentralSeries n)).trans
      (MulEquiv.subgroupCongr
        (Subgroup.map_top_lowerCentralSeries_of_surjective e.surjective n))
  comm_diag f := by
    have hf : f = fun i ↦ ((Quotient.out (f i) : G) : G ⧸ Subgroup.upperCentralSeries G n) := by
      ext i
      exact (Quotient.out_eq (f i)).symm
    rw [hf, QuotientGroup.iteratedCommMap_mk]
    have hfun :
        (fun i ↦
          QuotientGroup.congr (Subgroup.upperCentralSeries G n) (Subgroup.upperCentralSeries H n)
            e (Subgroup.map_upperCentralSeries_mulEquiv e n)
            ((Quotient.out (f i) : G) : G ⧸ Subgroup.upperCentralSeries G n)) =
          fun i ↦ ((e (Quotient.out (f i)) : H) : H ⧸ Subgroup.upperCentralSeries H n) := by
      ext i
      rfl
    rw [hfun, QuotientGroup.iteratedCommMap_mk]
    ext
    exact MonoidHom.map_leftIteratedComm e n (fun i ↦ Quotient.out (f i))

end NIsoclinism

namespace IsNIsoclinic

/-- Reflexivity of `Group.IsNIsoclinic`. -/
theorem refl (n : ℕ) (G : Type u) [Group G] : IsNIsoclinic n G G :=
  ⟨NIsoclinism.refl n G⟩

variable {n : ℕ} {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

/-- Symmetry of `Group.IsNIsoclinic`. -/
theorem symm (h : IsNIsoclinic n G H) : IsNIsoclinic n H G :=
  h.map NIsoclinism.symm

/-- Transitivity of `Group.IsNIsoclinic`. -/
theorem trans (h₁ : IsNIsoclinic n G H) (h₂ : IsNIsoclinic n H K) : IsNIsoclinic n G K :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- Isomorphic groups are $n$-isoclinic for every `n : ℕ`. -/
theorem of_mulEquiv (n : ℕ) (e : G ≃* H) : IsNIsoclinic n G H :=
  ⟨NIsoclinism.ofMulEquiv n e⟩

end IsNIsoclinic

section EquivalenceOne

/-- Canonical isomorphism `G ⧸ Z_1(G) ≃* G ⧸ Z(G)`. -/
private def quotUpperOneEquivCenter (G : Type u) [Group G] :
    G ⧸ Subgroup.upperCentralSeries G 1 ≃* G ⧸ Subgroup.center G :=
  QuotientGroup.quotientMulEquivOfEq (Subgroup.upperCentralSeries_one (G := G))

/-- Canonical isomorphism `γ_1(G) ≃* [G, G]`. -/
private def lowerOneEquivCommutator (G : Type u) [Group G] :
    ↥((⊤ : Subgroup G).lowerCentralSeries 1) ≃* ↥(_root_.commutator G) :=
  MulEquiv.subgroupCongr (Subgroup.top_lowerCentralSeries_one (G := G))

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Canonical equivalence between Hall's isoclinisms `Isoclinism G H` and $1$-isoclinisms
`NIsoclinism 1 G H`. -/
def isoclinismEquivNIsoclinismOne : Isoclinism G H ≃ NIsoclinism 1 G H where
  toFun e :=
    { quotUpperEquiv :=
        ((quotUpperOneEquivCenter G).trans e.quotCenterEquiv).trans
          (quotUpperOneEquivCenter H).symm
      lowerCentralEquiv :=
        ((lowerOneEquivCommutator G).trans e.commutatorEquiv).trans
          (lowerOneEquivCommutator H).symm
      comm_diag f := by
        have hf :
            f = fun i ↦ ((Quotient.out (f i) : G) : G ⧸ Subgroup.upperCentralSeries G 1) := by
          ext i
          exact (Quotient.out_eq (f i)).symm
        rw [hf, QuotientGroup.iteratedCommMap_mk]
        set x₀ := Quotient.out (f 0)
        set x₁ := Quotient.out (f 1)
        obtain ⟨y₀, hy₀⟩ := QuotientGroup.mk_surjective
          (e.quotCenterEquiv (x₀ : G ⧸ Subgroup.center G))
        obtain ⟨y₁, hy₁⟩ := QuotientGroup.mk_surjective
          (e.quotCenterEquiv (x₁ : G ⧸ Subgroup.center G))
        have hfun :
            (fun i : Fin 2 ↦
              (((quotUpperOneEquivCenter G).trans e.quotCenterEquiv).trans
                (quotUpperOneEquivCenter H).symm)
                ((Quotient.out (f i) : G) : G ⧸ Subgroup.upperCentralSeries G 1)) =
              fun i : Fin 2 ↦ ((![y₀, y₁] i : H) : H ⧸ Subgroup.upperCentralSeries H 1) := by
          ext i
          fin_cases i
          · change (quotUpperOneEquivCenter H).symm
                (e.quotCenterEquiv (x₀ : G ⧸ Subgroup.center G)) =
              (y₀ : H ⧸ Subgroup.upperCentralSeries H 1)
            rw [← hy₀]
            rfl
          · change (quotUpperOneEquivCenter H).symm
                (e.quotCenterEquiv (x₁ : G ⧸ Subgroup.center G)) =
              (y₁ : H ⧸ Subgroup.upperCentralSeries H 1)
            rw [← hy₁]
            rfl
        rw [hfun, QuotientGroup.iteratedCommMap_mk]
        ext
        have hval :
            ((((lowerOneEquivCommutator G).trans e.commutatorEquiv).trans
              (lowerOneEquivCommutator H).symm)
              ⟨Group.leftIteratedComm 1 (fun i ↦ Quotient.out (f i)),
                Group.leftIteratedComm_mem_lowerCentralSeries 1 _⟩ : H) =
              (e.commutatorEquiv
                ⟨⁅x₀, x₁⁆,
                  Subgroup.commutator_mem_commutator (Subgroup.mem_top x₀)
                    (Subgroup.mem_top x₁)⟩ : H) := by
          simp only [MulEquiv.trans_apply, lowerOneEquivCommutator, Group.leftIteratedComm_one]
          rfl
        rw [hval]
        simpa [Group.leftIteratedComm_one] using
          e.coe_commutatorEquiv_commutatorElement x₀ x₁ y₀ y₁ hy₀.symm hy₁.symm }
  invFun e :=
    { quotCenterEquiv :=
        ((quotUpperOneEquivCenter G).symm.trans e.quotUpperEquiv).trans
          (quotUpperOneEquivCenter H)
      commutatorEquiv :=
        ((lowerOneEquivCommutator G).symm.trans e.lowerCentralEquiv).trans
          (lowerOneEquivCommutator H)
      comm_diag u v := by
        refine QuotientGroup.induction_on u fun x ↦ ?_
        refine QuotientGroup.induction_on v fun y ↦ ?_
        obtain ⟨x', hx'⟩ := QuotientGroup.mk_surjective
          (e.quotUpperEquiv (x : G ⧸ Subgroup.upperCentralSeries G 1))
        obtain ⟨y', hy'⟩ := QuotientGroup.mk_surjective
          (e.quotUpperEquiv (y : G ⧸ Subgroup.upperCentralSeries G 1))
        have hx'' :
            (((quotUpperOneEquivCenter G).symm.trans e.quotUpperEquiv).trans
              (quotUpperOneEquivCenter H)) (x : G ⧸ Subgroup.center G) =
              (x' : H ⧸ Subgroup.center H) := by
          change (quotUpperOneEquivCenter H)
            (e.quotUpperEquiv (x : G ⧸ Subgroup.upperCentralSeries G 1)) = _
          rw [← hx']
          rfl
        have hy'' :
            (((quotUpperOneEquivCenter G).symm.trans e.quotUpperEquiv).trans
              (quotUpperOneEquivCenter H)) (y : G ⧸ Subgroup.center G) =
              (y' : H ⧸ Subgroup.center H) := by
          change (quotUpperOneEquivCenter H)
            (e.quotUpperEquiv (y : G ⧸ Subgroup.upperCentralSeries G 1)) = _
          rw [← hy']
          rfl
        rw [hx'', hy'']
        simp only [QuotientGroup.centralCommutator_mk]
        have hstep := e.coe_lowerCentralEquiv_leftIteratedComm ![x, y] ![x', y'] (by
          intro i
          fin_cases i
          · exact hx'.symm
          · exact hy'.symm)
        have hval :
            ((((lowerOneEquivCommutator G).symm.trans e.lowerCentralEquiv).trans
              (lowerOneEquivCommutator H))
              ⟨⁅x, y⁆,
                Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : H) =
              (e.lowerCentralEquiv
                ⟨Group.leftIteratedComm 1 ![x, y],
                  Group.leftIteratedComm_mem_lowerCentralSeries 1 ![x, y]⟩ : H) := by
          simp only [MulEquiv.trans_apply, lowerOneEquivCommutator, Group.leftIteratedComm_one]
          rfl
        rw [hval, hstep]
        simp [Group.leftIteratedComm_one] }
  left_inv e := by
    ext u
    · simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    · simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  right_inv e := by
    ext u
    · simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    · simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- Projection formula for `Group.isoclinismEquivNIsoclinismOne`. -/
theorem isoclinismEquivNIsoclinismOne_quotUpperEquiv (e : Isoclinism G H) :
    (isoclinismEquivNIsoclinismOne e).quotUpperEquiv =
      ((QuotientGroup.quotientMulEquivOfEq (Subgroup.upperCentralSeries_one (G := G))).trans
        e.quotCenterEquiv).trans
        (QuotientGroup.quotientMulEquivOfEq (Subgroup.upperCentralSeries_one (G := H))).symm := by
  rfl

/-- Hall isoclinism coincides with $1$-isoclinism. -/
theorem isIsoclinic_iff_isNIsoclinic_one : IsIsoclinic G H ↔ IsNIsoclinic 1 G H :=
  isoclinismEquivNIsoclinismOne.nonempty_congr

end EquivalenceOne

section NilpotentClass

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- If `(⊤ : Subgroup G).lowerCentralSeries n = ⊥`, then `Subgroup.upperCentralSeries G n = ⊤`. -/
private lemma upperCentralSeries_eq_top_of_lowerCentralSeries_eq_bot {n : ℕ}
    (hG : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) :
    Subgroup.upperCentralSeries G n = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [Subgroup.mem_upperCentralSeries_iff_leftIteratedComm]
  intro f
  have hmem := Group.leftIteratedComm_mem_lowerCentralSeries n (Fin.cons x f)
  rw [hG, Subgroup.mem_bot] at hmem
  exact hmem

/-- Any two groups whose $n$-th lower central series subgroups vanish are $n$-isoclinic. -/
theorem isNIsoclinic_of_lowerCentralSeries_eq_bot {n : ℕ}
    (hG : (⊤ : Subgroup G).lowerCentralSeries n = ⊥)
    (hH : (⊤ : Subgroup H).lowerCentralSeries n = ⊥) :
    IsNIsoclinic n G H := by
  have hZG : Subgroup.upperCentralSeries G n = ⊤ :=
    upperCentralSeries_eq_top_of_lowerCentralSeries_eq_bot hG
  have hZH : Subgroup.upperCentralSeries H n = ⊤ :=
    upperCentralSeries_eq_top_of_lowerCentralSeries_eq_bot hH
  have hqG : Subsingleton (G ⧸ Subgroup.upperCentralSeries G n) := by
    refine ⟨fun a b ↦ QuotientGroup.induction_on a fun x ↦ QuotientGroup.induction_on b fun y ↦ ?_⟩
    rw [QuotientGroup.eq, hZG]
    exact Subgroup.mem_top _
  have hqH : Subsingleton (H ⧸ Subgroup.upperCentralSeries H n) := by
    refine ⟨fun a b ↦ QuotientGroup.induction_on a fun x ↦ QuotientGroup.induction_on b fun y ↦ ?_⟩
    rw [QuotientGroup.eq, hZH]
    exact Subgroup.mem_top _
  have hlG : Subsingleton ↥((⊤ : Subgroup G).lowerCentralSeries n) := by
    rw [hG]
    infer_instance
  have hlH : Subsingleton ↥((⊤ : Subgroup H).lowerCentralSeries n) := by
    rw [hH]
    infer_instance
  refine ⟨{
    quotUpperEquiv :=
      { toFun := fun _ ↦ 1
        invFun := fun _ ↦ 1
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ (one_mul 1).symm }
    lowerCentralEquiv :=
      { toFun := fun _ ↦ 1
        invFun := fun _ ↦ 1
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ (one_mul 1).symm }
    comm_diag := fun _ ↦ Subsingleton.elim _ _ }⟩

/-- Any two nilpotent groups of nilpotency class at most `n` are $n$-isoclinic. -/
theorem isNIsoclinic_of_nilpotencyClass_le [IsNilpotent G] [IsNilpotent H] {n : ℕ}
    (hG : nilpotencyClass G ≤ n) (hH : nilpotencyClass H ≤ n) :
    IsNIsoclinic n G H := by
  have hG' : (⊤ : Subgroup G).lowerCentralSeries n = ⊥ :=
    le_bot_iff.mp ((Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) hG).trans_eq
      (Subgroup.lowerCentralSeries_nilpotencyClass (G := G)))
  have hH' : (⊤ : Subgroup H).lowerCentralSeries n = ⊥ :=
    le_bot_iff.mp ((Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup H) hH).trans_eq
      (Subgroup.lowerCentralSeries_nilpotencyClass (G := H)))
  exact isNIsoclinic_of_lowerCentralSeries_eq_bot hG' hH'

/-- Any two abelian groups are $1$-isoclinic. -/
theorem isNIsoclinic_one_of_isMulCommutative [IsMulCommutative G] [IsMulCommutative H] :
    IsNIsoclinic 1 G H :=
  isNIsoclinic_of_lowerCentralSeries_eq_bot
    (Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance)
    (Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance)

/-- Any two abelian groups are isoclinic. -/
theorem isIsoclinic_of_isMulCommutative [IsMulCommutative G] [IsMulCommutative H] :
    IsIsoclinic G H :=
  isIsoclinic_iff_isNIsoclinic_one.mpr isNIsoclinic_one_of_isMulCommutative

end NilpotentClass

/-! ### Classical Non-Isomorphic Isoclinic Witness: `QuaternionGroup 2` and `DihedralGroup 4` -/

section Witness

/-- Explicit surjective homomorphism `QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2)`
whose kernel is `Subgroup.center (QuaternionGroup 2)`. -/
private def quaternionTwoToKleinFour :
    QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun
    | .a i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 0)
    | .xa i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 1)
  map_one' := rfl
  map_mul' := by decide

private lemma surjective_quaternionTwoToKleinFour :
    Function.Surjective quaternionTwoToKleinFour := by
  intro y
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = y :=
    ⟨Multiplicative.toAdd y, rfl⟩
  fin_cases u <;> fin_cases v
  · exact ⟨QuaternionGroup.a 0, rfl⟩
  · exact ⟨QuaternionGroup.xa 0, rfl⟩
  · exact ⟨QuaternionGroup.a 1, rfl⟩
  · exact ⟨QuaternionGroup.xa 1, rfl⟩

private lemma center_quaternionTwo_eq_ker :
    Subgroup.center (QuaternionGroup 2) = quaternionTwoToKleinFour.ker := by
  ext g
  rw [Subgroup.mem_center_iff, MonoidHom.mem_ker]
  revert g
  decide

private noncomputable def quaternionTwoQuotientCenterEquiv :
    QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2) ≃*
      Multiplicative (ZMod 2 × ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq center_quaternionTwo_eq_ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective quaternionTwoToKleinFour
      surjective_quaternionTwoToKleinFour)

private lemma mem_commutator_quaternionTwo_iff (g : QuaternionGroup 2) :
    g ∈ _root_.commutator (QuaternionGroup 2) ↔
      g = QuaternionGroup.a 0 ∨ g = QuaternionGroup.a 2 := by
  constructor
  · intro hg
    have hle : _root_.commutator (QuaternionGroup 2) ≤ quaternionTwoToKleinFour.ker := by
      change ⁅(⊤ : Subgroup (QuaternionGroup 2)), (⊤ : Subgroup (QuaternionGroup 2))⁆ ≤ _
      rw [Subgroup.commutator_le]
      intro x _ y _
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    have hk : quaternionTwoToKleinFour g = 1 := hle hg
    clear hg hle
    revert g hk
    decide
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · have h : ⁅QuaternionGroup.a (1 : ZMod (2 * 2)),
          QuaternionGroup.xa (0 : ZMod (2 * 2))⁆ = QuaternionGroup.a 2 := by
        decide
      rw [← h]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma mem_commutator_dihedralFour_iff (g : DihedralGroup 4) :
    g ∈ _root_.commutator (DihedralGroup 4) ↔
      g = DihedralGroup.r 0 ∨ g = DihedralGroup.r 2 := by
  constructor
  · intro hg
    have hle : _root_.commutator (DihedralGroup 4) ≤ DihedralGroup.toKleinFourHom.ker := by
      change ⁅(⊤ : Subgroup (DihedralGroup 4)), (⊤ : Subgroup (DihedralGroup 4))⁆ ≤ _
      rw [Subgroup.commutator_le]
      intro x _ y _
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    have hk : DihedralGroup.toKleinFourHom g = 1 := hle hg
    cases g with
    | r i =>
        rw [DihedralGroup.toKleinFourHom_r] at hk
        fin_cases i
        · left; rfl
        · exfalso; exact (by decide : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ≠ 1) hk
        · right; rfl
        · exfalso; exact (by decide : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ≠ 1) hk
    | sr i =>
        rw [DihedralGroup.toKleinFourHom_sr] at hk
        fin_cases i <;>
          exact absurd hk (by decide)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · have h : ⁅DihedralGroup.r (1 : ZMod 4), DihedralGroup.sr (0 : ZMod 4)⁆ =
          DihedralGroup.r 2 := by decide
      rw [← h]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Map sending the commutator subgroup `{a 0, a 2}` of `QuaternionGroup 2` to `{r 0, r 2}` in
`DihedralGroup 4`. -/
private def commutatorQuaternionTwoToDihedralFour (g : QuaternionGroup 2) : DihedralGroup 4 :=
  if g = QuaternionGroup.a 0 then DihedralGroup.r 0 else DihedralGroup.r 2

/-- Inverse map sending `{r 0, r 2}` in `DihedralGroup 4` to `{a 0, a 2}` in
`QuaternionGroup 2`. -/
private def commutatorDihedralFourToQuaternionTwo (g : DihedralGroup 4) : QuaternionGroup 2 :=
  if g = DihedralGroup.r 0 then QuaternionGroup.a 0 else QuaternionGroup.a 2

private def commutatorEquivQuaternionTwoDihedralFour :
    ↥(_root_.commutator (QuaternionGroup 2)) ≃* ↥(_root_.commutator (DihedralGroup 4)) where
  toFun g :=
    ⟨commutatorQuaternionTwoToDihedralFour g.val,
      (mem_commutator_dihedralFour_iff _).mpr <| by
        rcases (mem_commutator_quaternionTwo_iff g.val).mp g.property with h | h <;>
          rw [h] <;> decide⟩
  invFun g :=
    ⟨commutatorDihedralFourToQuaternionTwo g.val,
      (mem_commutator_quaternionTwo_iff _).mpr <| by
        rcases (mem_commutator_dihedralFour_iff g.val).mp g.property with h | h <;>
          rw [h] <;> decide⟩
  left_inv g := by
    ext
    rcases (mem_commutator_quaternionTwo_iff g.val).mp g.property with h | h <;>
      dsimp <;> rw [h] <;> decide
  right_inv g := by
    ext
    rcases (mem_commutator_dihedralFour_iff g.val).mp g.property with h | h <;>
      dsimp <;> rw [h] <;> decide
  map_mul' g₁ g₂ := by
    ext
    rcases (mem_commutator_quaternionTwo_iff g₁.val).mp g₁.property with h₁ | h₁ <;>
      rcases (mem_commutator_quaternionTwo_iff g₂.val).mp g₂.property with h₂ | h₂ <;>
      change commutatorQuaternionTwoToDihedralFour (g₁.val * g₂.val) =
        commutatorQuaternionTwoToDihedralFour g₁.val *
          commutatorQuaternionTwoToDihedralFour g₂.val <;>
      rw [h₁, h₂] <;> decide

private def quaternionTwoToDihedralFourRep : QuaternionGroup 2 → DihedralGroup 4
  | .a i => DihedralGroup.r i
  | .xa i => DihedralGroup.sr i

private lemma toKleinFour_rep (x : QuaternionGroup 2) :
    DihedralGroup.toKleinFourHom (quaternionTwoToDihedralFourRep x) =
      quaternionTwoToKleinFour x := by
  cases x with
  | a i =>
      simp [quaternionTwoToDihedralFourRep, quaternionTwoToKleinFour,
        DihedralGroup.toKleinFourHom_r]
  | xa i =>
      simp [quaternionTwoToDihedralFourRep, quaternionTwoToKleinFour,
        DihedralGroup.toKleinFourHom_sr]

private lemma commutator_rep_compat (x y : QuaternionGroup 2) :
    commutatorQuaternionTwoToDihedralFour ⁅x, y⁆ =
      ⁅quaternionTwoToDihedralFourRep x, quaternionTwoToDihedralFourRep y⁆ := by
  revert x y
  decide

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) and the dihedral group $D_8$
(`DihedralGroup 4`) are isoclinic. -/
theorem isIsoclinic_quaternionTwo_dihedralFour :
    IsIsoclinic (QuaternionGroup 2) (DihedralGroup 4) := by
  refine ⟨{
    quotCenterEquiv :=
      quaternionTwoQuotientCenterEquiv.trans DihedralGroup.quotientCenterFourMulEquiv.symm
    commutatorEquiv := commutatorEquivQuaternionTwoDihedralFour
    comm_diag := fun u v ↦ ?_ }⟩
  refine QuotientGroup.induction_on u fun x ↦ ?_
  refine QuotientGroup.induction_on v fun y ↦ ?_
  have hrep : ∀ g : QuaternionGroup 2,
      (quaternionTwoQuotientCenterEquiv.trans DihedralGroup.quotientCenterFourMulEquiv.symm)
          (g : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) =
        (quaternionTwoToDihedralFourRep g :
          DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) := by
    intro g
    apply DihedralGroup.quotientCenterFourMulEquiv.injective
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    have h1 :
        quaternionTwoQuotientCenterEquiv
            (g : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) =
          quaternionTwoToKleinFour g := rfl
    have h2 :
        DihedralGroup.quotientCenterFourMulEquiv
            (quaternionTwoToDihedralFourRep g :
              DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) =
          DihedralGroup.toKleinFourHom (quaternionTwoToDihedralFourRep g) := by
      cases g with
      | a i =>
          simp [quaternionTwoToDihedralFourRep, DihedralGroup.quotientCenterFourMulEquiv_mk_r,
            DihedralGroup.toKleinFourHom_r]
      | xa i =>
          simp [quaternionTwoToDihedralFourRep, DihedralGroup.quotientCenterFourMulEquiv_mk_sr,
            DihedralGroup.toKleinFourHom_sr]
    rw [h1, h2, toKleinFour_rep]
  rw [hrep x, hrep y]
  simp only [QuotientGroup.centralCommutator_mk]
  exact commutator_rep_compat x y

/-- `QuaternionGroup 2` and `DihedralGroup 4` are not isomorphic, witnessing that isoclinism is
strictly coarser than group isomorphism. -/
theorem not_nonempty_mulEquiv_quaternionTwo_dihedralFour :
    IsEmpty (QuaternionGroup 2 ≃* DihedralGroup 4) := by
  refine ⟨fun e ↦ ?_⟩
  have hsq : ∀ x : QuaternionGroup 2, x * x = 1 →
      x = QuaternionGroup.a 0 ∨ x = QuaternionGroup.a 2 := by
    decide
  have h0 : e.symm (DihedralGroup.r 0) * e.symm (DihedralGroup.r 0) = 1 := by
    rw [← map_mul, show DihedralGroup.r (0 : ZMod 4) * DihedralGroup.r 0 = 1 by decide, map_one]
  have h2 : e.symm (DihedralGroup.r 2) * e.symm (DihedralGroup.r 2) = 1 := by
    rw [← map_mul, show DihedralGroup.r (2 : ZMod 4) * DihedralGroup.r 2 = 1 by decide, map_one]
  have hs : e.symm (DihedralGroup.sr 0) * e.symm (DihedralGroup.sr 0) = 1 := by
    rw [← map_mul, show DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 0 = 1 by decide, map_one]
  rcases hsq _ h0 with h0' | h0' <;>
    rcases hsq _ h2 with h2' | h2' <;>
    rcases hsq _ hs with hs' | hs'
  · exact absurd (e.symm.injective (h0'.trans h2'.symm)) (by decide)
  · exact absurd (e.symm.injective (h0'.trans h2'.symm)) (by decide)
  · exact absurd (e.symm.injective (h0'.trans hs'.symm)) (by decide)
  · exact absurd (e.symm.injective (h2'.trans hs'.symm)) (by decide)
  · exact absurd (e.symm.injective (h2'.trans hs'.symm)) (by decide)
  · exact absurd (e.symm.injective (h0'.trans hs'.symm)) (by decide)
  · exact absurd (e.symm.injective (h0'.trans h2'.symm)) (by decide)
  · exact absurd (e.symm.injective (h0'.trans h2'.symm)) (by decide)

end Witness

end Group
