module

public import PaperLib.GroupTheory.Centralizer.Invariant
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.Subgroup.CongruencePartition
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Small Centralizer Counts: Universal CA-Rigidity ($n \le 9$) and Classification for $n \le 5$

Every group $G$ with at most $9$ element centralizers is a CA-group, no group has exactly $2$ or
$3$ centralizers, and the central quotient $G / Z(G)$ of any $n$-centralizer group with
$n \in \{4, 5\}$ is classified completely:

1. **Lower bounds and universal CA-rigidity**: no group has $2$ or $3$ centralizers, every
   non-abelian $n$-centralizer group has $n \ge 4$, and every $n$-centralizer group with $n \le 9$
   is a CA-group (`Group.isCAGroup_of_hasCentralizerCount_le_nine`).
2. **Central-quotient partition arithmetic and elimination criteria**: for a finite non-abelian
   CA-group $G$ with $n$ centralizers, the images `Group.quotientCentSet G` of the $n - 1$ proper
   centralizers in $Q = G / Z(G)$ form a conjugation-invariant, pairwise trivially intersecting
   covering of $Q$ by abelian proper nontrivial subgroups obeying
   $|Q| + (n - 2) = \sum_{H} |H|$, with maximal order $a_1$ and complementary factor
   $r_1 = |Q| / a_1$ satisfying $2 \le a_1, r_1 \le n - 2$, together with normality, Sylow
   counting, coprime-commutation, normal-Sylow divisibility, and congruence-partition criteria.
3. **Classification of $G / Z(G)$ for $n \in \{4, 5\}$**:
   - $n = 4$: $G / Z(G) \cong C_2 \times C_2$;
   - $n = 5$: $G / Z(G) \cong D_3$ or $C_3 \times C_3$.

(The companion modules `PaperLib.GroupTheory.Centralizer.SmallCountSix`, `SmallCountEight`,
and `SmallCountNine` build on these results to classify $n \in \{6, 7, 8, 9\}$ and establish the
affine-group Frobenius witnesses.)

## Main declarations

* `Group.not_hasCentralizerCount_two`, `Group.not_hasCentralizerCount_three`,
  `Group.four_le_of_hasCentralizerCount_of_not_isMulCommutative`,
  `Group.isCAGroup_of_hasCentralizerCount_le_nine`.
* `Group.quotientCentSet`, `Group.quotientCentSet_def`, `Group.mem_quotientCentSet_iff`,
  `Group.ncard_quotientCentSet_eq_sub_one`, `Group.isMulCommutative_of_mem_quotientCentSet`,
  `Group.card_bounds_of_mem_quotientCentSet`, `Group.pairwise_inf_eq_bot_quotientCentSet`,
  `Group.conj_smul_mem_quotientCentSet`, `Group.sum_natCard_quotientCentSet_eq`,
  `Group.exists_max_natCard_quotientCentSet`.
* `Group.normal_of_unique_natCard_quotientCentSet`, `Group.card_filter_sylow_quotientCentSet_eq`,
  `Group.not_coprime_commute_of_mem_quotientCentSet`,
  `Group.not_prime_dvd_of_normal_sylow_mem_quotientCentSet`,
  `Group.isMulCommutative_and_exists_prime_pow_eq_one_of_quotientCentSet_card_eq_sqrt`,
  `Group.nonempty_mulEquiv_fin_zmod_of_pow_prime_eq_one`.
* `Group.nonempty_quotient_center_mulEquiv_of_hasCentralizerCount_four`,
  `Group.quotient_center_of_hasCentralizerCount_five`.

## References

* Sekhar Jyoti Baishya, *On groups with same number of centralizers*, arXiv:2305.17621 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement IsMulCommutative Pointwise

namespace Group

/-! ### 1. Lower Bounds ($n \notin \{2, 3\}$) and Universal CA-Rigidity ($n \le 9$) -/

section SmallCountCARigidity

private lemma bijective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩

private lemma card_filter_mem_subgroup {Q : Type*} [Group Q] [Fintype Q] (H : Subgroup Q)
    [DecidablePred (· ∈ H)] : (Finset.univ.filter fun q : Q ↦ q ∈ H).card = Nat.card ↥H := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_filter])

private lemma card_filter_mem_subgroup_ne_one {Q : Type*} [Group Q] [Fintype Q] (H : Subgroup Q)
    [DecidablePred fun q : Q ↦ q ∈ H ∧ q ≠ 1] :
    (Finset.univ.filter fun q : Q ↦ q ∈ H ∧ q ≠ 1).card = Nat.card ↥H - 1 := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Q ↦ q ∈ H) (p := fun q : Q ↦ q ≠ 1)
  have heq : (Finset.univ.filter fun q : Q ↦ q ∈ H).filter (fun q : Q ↦ q ≠ 1) =
      Finset.univ.filter fun q : Q ↦ q ∈ H ∧ q ≠ 1 := by ext q; simp
  have hones : (Finset.univ.filter fun q : Q ↦ q ∈ H).filter (fun q : Q ↦ ¬ q ≠ 1) = {1} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ one_mem _, h⟩⟩
  rw [heq, hones, Finset.card_singleton, card_filter_mem_subgroup] at hpart
  have hsub : (Finset.univ.filter fun q : Q ↦ q ∈ H ∧ q ≠ 1).card = Nat.card ↥H - 1 :=
    Nat.eq_sub_of_add_eq hpart
  convert hsub

private lemma not_union_two_proper_subgroups {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h₁ : H₁ ≠ ⊤) (h₂ : H₂ ≠ ⊤) : ∃ g : G, g ∉ H₁ ∧ g ∉ H₂ := by
  have ⟨a, ha⟩ : ∃ a : G, a ∉ H₁ := by
    by_contra h; push Not at h; exact h₁ (eq_top_iff.mpr fun x _ ↦ h x)
  have ⟨b, hb⟩ : ∃ b : G, b ∉ H₂ := by
    by_contra h; push Not at h; exact h₂ (eq_top_iff.mpr fun x _ ↦ h x)
  by_cases ha₂ : a ∈ H₂
  · by_cases hb₁ : b ∈ H₁
    · exact ⟨a * b, fun hab ↦ ha (by simpa using H₁.mul_mem hab (H₁.inv_mem hb₁)),
        fun hab ↦ hb (by simpa using H₂.mul_mem (H₂.inv_mem ha₂) hab)⟩
    · exact ⟨b, hb₁, hb⟩
  · exact ⟨a, ha, ha₂⟩

private lemma isMulCommutative_of_union_three_proper_subgroups {G : Type*} [Group G]
    {A B C : Subgroup G} (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hC : C ≠ ⊤)
    (hcov : ∀ g : G, g ∈ A ∨ g ∈ B ∨ g ∈ C) {x₀ : G} (hx₀A : x₀ ∈ A) (hx₀C : x₀ ∉ C)
    (hx₀_cent : ∀ a ∈ A, Commute x₀ a) (hC_comm : IsMulCommutative C) :
    IsMulCommutative A := by
  have hAB_le_C : ∀ u ∈ A, u ∈ B → u ∈ C := by
    obtain ⟨c, hcA, hcB⟩ := not_union_two_proper_subgroups hA hB
    have hcC : c ∈ C := (hcov c).resolve_left hcA |>.resolve_left hcB
    intro u huA huB
    have hucC : u * c ∈ C := (hcov (u * c)).resolve_left
      (fun h ↦ hcA (by simpa using A.mul_mem (A.inv_mem huA) h)) |>.resolve_left
      (fun h ↦ hcB (by simpa using B.mul_mem (B.inv_mem huB) h))
    simpa only [mul_inv_cancel_right] using C.mul_mem hucC (C.inv_mem hcC)
  obtain ⟨b, hbA, hbC⟩ := not_union_two_proper_subgroups hA hC
  have hbB : b ∈ B := (hcov b).resolve_left hbA |>.resolve_right hbC
  have hdiff : ∀ x ∈ A, x ∉ C → x₀⁻¹ * x ∈ C := fun x hxA hxC ↦ by
    have hbxC : b * x ∈ C := (hcov (b * x)).resolve_left
      (fun h ↦ hbA (by simpa using A.mul_mem h (A.inv_mem hxA))) |>.resolve_left
      (fun h ↦ hxC (hAB_le_C x hxA (by simpa using B.mul_mem (B.inv_mem hbB) h)))
    have hbx₀C : b * x₀ ∈ C := (hcov (b * x₀)).resolve_left
      (fun h ↦ hbA (by simpa using A.mul_mem h (A.inv_mem hx₀A))) |>.resolve_left
      (fun h ↦ hx₀C (hAB_le_C x₀ hx₀A (by simpa using B.mul_mem (B.inv_mem hbB) h)))
    simpa [mul_assoc] using C.mul_mem (C.inv_mem hbx₀C) hbxC
  have hcommC : ∀ {u v : G}, u ∈ C → v ∈ C → Commute u v := fun {u v} hu hv ↦
    congrArg Subtype.val (@mul_comm' _ _ hC_comm ⟨u, hu⟩ ⟨v, hv⟩)
  refine ⟨⟨fun ⟨u, huA⟩ ⟨v, hvA⟩ ↦ Subtype.ext ?_⟩⟩
  change u * v = v * u
  by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
  · exact (hcommC huC hvC).eq
  · rw [show v = x₀ * (x₀⁻¹ * v) from (mul_inv_cancel_left x₀ v).symm]
    exact ((hx₀_cent u huA).symm.mul_right (hcommC huC (hdiff v hvA hvC))).eq
  · rw [show u = x₀ * (x₀⁻¹ * u) from (mul_inv_cancel_left x₀ u).symm]
    exact ((hx₀_cent v hvA).mul_left (hcommC (hdiff u huA huC) hvC)).eq
  · have h2 : Commute x₀ (x₀⁻¹ * v) := hx₀_cent _ (A.mul_mem (A.inv_mem hx₀A) hvA)
    have h3 : Commute (x₀⁻¹ * u) x₀ := (hx₀_cent _ (A.mul_mem (A.inv_mem hx₀A) huA)).symm
    rw [show u = x₀ * (x₀⁻¹ * u) from (mul_inv_cancel_left x₀ u).symm,
      show v = x₀ * (x₀⁻¹ * v) from (mul_inv_cancel_left x₀ v).symm]
    exact (((Commute.refl x₀).mul_right h2).mul_left
      (h3.mul_right (hcommC (hdiff u huA huC) (hdiff v hvA hvC)))).eq

private lemma centralizer_ne_top_iff {G : Type*} [Group G] {x : G} :
    Subgroup.centralizer ({x} : Set G) ≠ ⊤ ↔ x ∉ Subgroup.center G :=
  not_congr (by simp [Subgroup.centralizer_eq_top_iff_subset])

/-- No group has exactly `2` element centralizers. -/
theorem not_hasCentralizerCount_two {G : Type*} [Group G] : ¬ HasCentralizerCount G 2 := by
  intro ⟨hfin, hcard⟩
  have hP_card : (centSet G \ {(⊤ : Subgroup G)}).ncard = 1 := by
    have h1 := Set.ncard_sdiff_singleton_add_one (top_mem_centSet (G := G)) hfin; omega
  obtain ⟨C, hC_eq⟩ := Set.ncard_eq_one.mp hP_card
  have hC_mem : C ∈ centSet G \ {(⊤ : Subgroup G)} := hC_eq ▸ Set.mem_singleton C
  refine hC_mem.2 (eq_top_iff.mpr fun x _ ↦ ?_)
  by_cases hxZ : x ∈ Subgroup.center G
  · obtain ⟨y, hy⟩ := hC_mem.1; exact hy ▸ Subgroup.center_le_centralizer _ hxZ
  · have hmem : Subgroup.centralizer ({x} : Set G) ∈ ({C} : Set (Subgroup G)) :=
      hC_eq ▸ ⟨⟨x, rfl⟩, centralizer_ne_top_iff.mpr hxZ⟩
    rw [← Set.mem_singleton_iff.mp hmem]; exact Subgroup.mem_centralizer_singleton_iff.mpr rfl

/-- No group has exactly `3` element centralizers. -/
theorem not_hasCentralizerCount_three {G : Type*} [Group G] : ¬ HasCentralizerCount G 3 := by
  intro ⟨hfin, hcard⟩
  have hP_card : (centSet G \ {(⊤ : Subgroup G)}).ncard = 2 := by
    have h1 := Set.ncard_sdiff_singleton_add_one (top_mem_centSet (G := G)) hfin; omega
  obtain ⟨C₁, C₂, _, hC_eq⟩ := Set.ncard_eq_two.mp hP_card
  have h1_mem : C₁ ∈ centSet G \ {(⊤ : Subgroup G)} := hC_eq ▸ Set.mem_insert C₁ {C₂}
  have h2_mem : C₂ ∈ centSet G \ {(⊤ : Subgroup G)} :=
    hC_eq ▸ Set.mem_insert_of_mem C₁ (Set.mem_singleton C₂)
  obtain ⟨g, hg₁, hg₂⟩ := not_union_two_proper_subgroups h1_mem.2 h2_mem.2
  by_cases hgZ : g ∈ Subgroup.center G
  · obtain ⟨y, hy⟩ := h1_mem.1; exact hg₁ (hy ▸ Subgroup.center_le_centralizer _ hgZ)
  · have hmem : Subgroup.centralizer ({g} : Set G) ∈ ({C₁, C₂} : Set (Subgroup G)) :=
      hC_eq ▸ ⟨⟨g, rfl⟩, centralizer_ne_top_iff.mpr hgZ⟩
    rcases Set.mem_insert_iff.mp hmem with h | h
    · exact hg₁ (h ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    · exact hg₂ ((Set.mem_singleton_iff.mp h) ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl)

/-- Every non-abelian `n`-centralizer group satisfies `4 ≤ n`. -/
theorem four_le_of_hasCentralizerCount_of_not_isMulCommutative {G : Type*} [Group G] {n : ℕ}
    (hG : HasCentralizerCount G n) (hnon : ¬ IsMulCommutative G) : 4 ≤ n := by
  have h1 := hG.one_le
  have hne1 : n ≠ 1 := fun hn ↦ hnon (hasCentralizerCount_one_iff_isMulCommutative.mp (hn ▸ hG))
  have hne2 : n ≠ 2 := fun hn ↦ not_hasCentralizerCount_two (hn ▸ hG)
  have hne3 : n ≠ 3 := fun hn ↦ not_hasCentralizerCount_three (hn ▸ hG)
  omega

private lemma commute_mul_left_iff_of_commute {G : Type*} [Group G] {z x y : G}
    (hzy : Commute z y) : Commute (z * x) y ↔ Commute x y := by
  refine ⟨fun h ↦ mul_left_cancel (a := z) ?_, fun h ↦ hzy.mul_left h⟩
  calc z * (x * y) = (z * x) * y := (mul_assoc _ _ _).symm
    _ = y * (z * x) := h.eq
    _ = (y * z) * x := (mul_assoc _ _ _).symm
    _ = (z * y) * x := by rw [hzy.symm.eq]
    _ = z * (y * x) := mul_assoc _ _ _

private lemma abelian_outside_of_card_le_four {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM_ne : M ≠ ⊤) (hZM : Subgroup.center G ≤ M)
    (hT_le : ({C : Subgroup G | ∃ y : G, y ∉ M ∧ Subgroup.centralizer ({y} : Set G) = C}).ncard
      ≤ 4) :
    ∀ C ∈ ({C : Subgroup G | ∃ y : G, y ∉ M ∧ Subgroup.centralizer ({y} : Set G) = C}),
      IsMulCommutative C := by
  classical
  set T : Set (Subgroup G) :=
    {C : Subgroup G | ∃ y : G, y ∉ M ∧ Subgroup.centralizer ({y} : Set G) = C}
  rintro C₁ ⟨y₁, hy₁M, rfl⟩
  by_contra hnon
  have ⟨a₁, ha₁, a₂, ha₂, hnc₁₂⟩ :
      ∃ a₁ ∈ Subgroup.centralizer ({y₁} : Set G), ∃ a₂ ∈ Subgroup.centralizer ({y₁} : Set G),
        ¬ Commute a₁ a₂ := by
    by_contra hall; push Not at hall
    exact hnon ⟨⟨fun u v ↦ Subtype.ext (hall u.val u.property v.val v.property).eq⟩⟩
  let a : Fin 3 → G := ![a₁, a₂, a₁ * a₂]
  have ha_mem : ∀ i : Fin 3, a i ∈ Subgroup.centralizer ({y₁} : Set G) := fun i ↦ by
    fin_cases i
    · exact ha₁
    · exact ha₂
    · exact Subgroup.mul_mem _ ha₁ ha₂
  have ha_nc : ∀ i j : Fin 3, i ≠ j → ¬ Commute (a i) (a j) := by
    have h13 : ¬ Commute a₁ (a₁ * a₂) := fun h ↦ hnc₁₂ <|
      mul_left_cancel (a := a₁) (by simpa [mul_assoc] using h.eq)
    have h23 : ¬ Commute a₂ (a₁ * a₂) := fun h ↦ hnc₁₂ <|
      (mul_right_cancel (b := a₂) (by simpa [mul_assoc] using h.eq)).symm
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [a]
    · exact absurd rfl hij
    · exact hnc₁₂
    · exact h13
    · exact fun h ↦ hnc₁₂ h.symm
    · exact absurd rfl hij
    · exact h23
    · exact fun h ↦ h13 h.symm
    · exact fun h ↦ h23 h.symm
    · exact absurd rfl hij
  let u : Fin 3 → G := fun i ↦ if a i ∈ M then y₁ * a i else a i
  have hu_mem : ∀ i : Fin 3, u i ∈ Subgroup.centralizer ({y₁} : Set G) := fun i ↦ by
    dsimp only [u]; split_ifs
    · exact Subgroup.mul_mem _ (Subgroup.mem_centralizer_singleton_iff.mpr rfl) (ha_mem i)
    · exact ha_mem i
  have hu_notM : ∀ i : Fin 3, u i ∉ M := fun i ↦ by
    dsimp only [u]; split_ifs with h
    · exact fun hm ↦ hy₁M (by simpa using M.mul_mem hm (M.inv_mem h))
    · exact h
  have hu_nc : ∀ i j : Fin 3, i ≠ j → ¬ Commute (u i) (u j) := fun i j hij ↦ by
    have hzi : Commute y₁ (a i) := (Subgroup.mem_centralizer_singleton_iff.mp (ha_mem i)).symm
    have hzj : Commute y₁ (a j) := (Subgroup.mem_centralizer_singleton_iff.mp (ha_mem j)).symm
    have hstep : Commute (u i) (u j) ↔ Commute (a i) (a j) := by
      dsimp only [u]; split_ifs
      · rw [commute_mul_left_iff_of_commute ((Commute.refl y₁).mul_right hzj),
          Commute.symm_iff, commute_mul_left_iff_of_commute hzi, Commute.symm_iff]
      · exact commute_mul_left_iff_of_commute hzj
      · rw [Commute.symm_iff, commute_mul_left_iff_of_commute hzi, Commute.symm_iff]
      · rfl
    exact hstep.not.mpr (ha_nc i j hij)
  have hC₁_ne : Subgroup.centralizer ({y₁} : Set G) ≠ ⊤ :=
    centralizer_ne_top_iff.mpr fun hy₁Z ↦ hy₁M (hZM hy₁Z)
  obtain ⟨y₂, hy₂M, hy₂C₁⟩ := not_union_two_proper_subgroups hM_ne hC₁_ne
  have hne_c : ∀ {x y t : G}, Commute t x → ¬ Commute t y →
      Subgroup.centralizer ({x} : Set G) ≠ Subgroup.centralizer {y} := fun htx hty heq ↦
    hty (Subgroup.mem_centralizer_singleton_iff.mp
      (heq ▸ Subgroup.mem_centralizer_singleton_iff.mpr htx.eq))
  have hy₁u : ∀ i : Fin 3, Commute y₁ (u i) := fun i ↦
    (Subgroup.mem_centralizer_singleton_iff.mp (hu_mem i)).symm
  have hy₁₂ : ¬ Commute y₁ y₂ := fun h ↦ hy₂C₁ (Subgroup.mem_centralizer_singleton_iff.mpr h.symm)
  let s : Finset (Subgroup G) :=
    {Subgroup.centralizer {y₁}, Subgroup.centralizer {u 0}, Subgroup.centralizer {u 1},
      Subgroup.centralizer {u 2}, Subgroup.centralizer {y₂}}
  have hs_sub : (s : Set (Subgroup G)) ⊆ T := by
    intro C hC; simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · exact ⟨y₁, hy₁M, rfl⟩
    · exact ⟨u 0, hu_notM 0, rfl⟩
    · exact ⟨u 1, hu_notM 1, rfl⟩
    · exact ⟨u 2, hu_notM 2, rfl⟩
    · exact ⟨y₂, hy₂M, rfl⟩
  have hs_card : s.card = 5 := by
    simp only [s]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hne_c (hy₁u 2) hy₁₂
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_c (Commute.refl (u 1)) (hu_nc 1 2 (by decide)), hne_c (hy₁u 1) hy₁₂⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_c (Commute.refl (u 0)) (hu_nc 0 1 (by decide)),
        hne_c (Commute.refl (u 0)) (hu_nc 0 2 (by decide)), hne_c (hy₁u 0) hy₁₂⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_c (hy₁u 1).symm (hu_nc 1 0 (by decide)),
        hne_c (hy₁u 0).symm (hu_nc 0 1 (by decide)),
        hne_c (hy₁u 0).symm (hu_nc 0 2 (by decide)), hne_c (Commute.refl y₁) hy₁₂⟩
  have h5 : 5 ≤ T.ncard := by
    rw [← hs_card, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hs_sub (Set.toFinite T)
  omega

private lemma six_le_ncard_centSetIn_of_mem_inf {G : Type*} [Group G] [Finite G]
    {x₀ u yᵢ : G} (hM_non : ¬ IsMulCommutative (Subgroup.centralizer ({x₀} : Set G)))
    (huM : u ∈ Subgroup.centralizer ({x₀} : Set G)) (huZ : u ∉ Subgroup.center G)
    (hyᵢM : yᵢ ∉ Subgroup.centralizer ({x₀} : Set G))
    (hyᵢu : yᵢ ∈ Subgroup.centralizer ({u} : Set G)) :
    6 ≤ (centSetIn G (Subgroup.centralizer ({x₀} : Set G))).ncard := by
  classical
  set M := Subgroup.centralizer ({x₀} : Set G)
  set S := centSetIn G M
  set K := Subgroup.centralizer ({u} : Set G)
  set v := x₀ * u
  set Kv := Subgroup.centralizer ({v} : Set G)
  have hx₀M : x₀ ∈ M := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hvM : v ∈ M := M.mul_mem hx₀M huM
  have hyᵢ_not_Kv : yᵢ ∉ Kv := fun h ↦ by
    have hcv : Commute yᵢ (x₀ * u) := Subgroup.mem_centralizer_singleton_iff.mp h
    have hcu : Commute yᵢ u := Subgroup.mem_centralizer_singleton_iff.mp hyᵢu
    have h1 : yᵢ * x₀ * u = x₀ * yᵢ * u := by
      calc yᵢ * x₀ * u = yᵢ * (x₀ * u) := mul_assoc _ _ _
        _ = (x₀ * u) * yᵢ := hcv.eq
        _ = x₀ * (u * yᵢ) := mul_assoc _ _ _
        _ = x₀ * (yᵢ * u) := by rw [hcu.symm.eq]
        _ = x₀ * yᵢ * u := (mul_assoc _ _ _).symm
    exact hyᵢM (Subgroup.mem_centralizer_singleton_iff.mpr (mul_right_cancel h1))
  have hK_ne_Kv : K ≠ Kv := fun heq ↦ hyᵢ_not_Kv (heq ▸ hyᵢu)
  have hKv_ne_top : Kv ≠ ⊤ := fun htop ↦ hyᵢ_not_Kv (htop ▸ Subgroup.mem_top yᵢ)
  have hK_ne_top : K ≠ ⊤ := centralizer_ne_top_iff.mpr huZ
  have hKv_mem : Kv ∈ S \ {(⊤ : Subgroup G)} := ⟨⟨v, hvM, rfl⟩, hKv_ne_top⟩
  have hK_mem : K ∈ (S \ {(⊤ : Subgroup G)}) \ {Kv} := ⟨⟨⟨u, huM, rfl⟩, hK_ne_top⟩, hK_ne_Kv⟩
  have hsub_eq : K.subgroupOf M = Kv.subgroupOf M := by
    ext ⟨m, hmM⟩
    simp only [Subgroup.mem_subgroupOf, K, Kv, v, Subgroup.mem_centralizer_singleton_iff]
    have hmx₀ : Commute x₀ m := (Subgroup.mem_centralizer_singleton_iff.mp hmM).symm
    conv_rhs => rw [Commute.symm_iff, commute_mul_left_iff_of_commute hmx₀]
    exact Commute.symm_iff
  have hsurj : ∀ D ∈ centSet M, ∃ C ∈ (S \ {(⊤ : Subgroup G)}) \ {Kv}, C.subgroupOf M = D := by
    rintro D ⟨m, rfl⟩
    by_cases hD : Subgroup.centralizer ({m} : Set M) = K.subgroupOf M
    · exact ⟨K, hK_mem, hD.symm⟩
    · by_cases hmZM : m ∈ Subgroup.center M
      · have htopM : Subgroup.centralizer ({m} : Set M) = ⊤ :=
          Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hmZM)
        have hM_sub : M.subgroupOf M = Subgroup.centralizer ({m} : Set M) := by
          rw [htopM, Subgroup.subgroupOf_self]
        have hM_ne_top : M ≠ ⊤ := fun htop ↦ hyᵢM (htop ▸ Subgroup.mem_top yᵢ)
        have hM_ne_Kv : M ≠ Kv := fun heq ↦
          hD (hM_sub.symm.trans ((congrArg (·.subgroupOf M) heq).trans hsub_eq.symm))
        exact ⟨M, ⟨⟨⟨x₀, hx₀M, rfl⟩, hM_ne_top⟩, hM_ne_Kv⟩, hM_sub⟩
      · have hmZG : (m : G) ∉ Subgroup.center G := fun hmem ↦ hmZM <|
          Subgroup.mem_center_iff.mpr fun a ↦ Subtype.ext (Subgroup.mem_center_iff.mp hmem a.val)
        have hCm_eq : (Subgroup.centralizer ({(m : G)} : Set G)).subgroupOf M =
            Subgroup.centralizer ({m} : Set M) := by
          ext a; simp [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
        have hCm_ne_Kv : Subgroup.centralizer ({(m : G)} : Set G) ≠ Kv := fun heq ↦
          hD (hCm_eq.symm.trans ((congrArg (·.subgroupOf M) heq).trans hsub_eq.symm))
        exact ⟨Subgroup.centralizer ({(m : G)} : Set G),
          ⟨⟨⟨m.val, m.property, rfl⟩, centralizer_ne_top_iff.mpr hmZG⟩, hCm_ne_Kv⟩, hCm_eq⟩
  have hle : (centSet M).ncard ≤ ((S \ {(⊤ : Subgroup G)}) \ {Kv}).ncard := by
    let g : centSet M → ↥((S \ {(⊤ : Subgroup G)}) \ {Kv}) := fun D ↦
      ⟨Classical.choose (hsurj D.val D.property), (Classical.choose_spec
          (hsurj D.val D.property)).1⟩
    have hginj : Function.Injective g := fun D₁ D₂ hD ↦ Subtype.ext <| by
      have h1 := (Classical.choose_spec (hsurj D₁.val D₁.property)).2
      have h2 := (Classical.choose_spec (hsurj D₂.val D₂.property)).2
      have hv : Classical.choose (hsurj D₁.val D₁.property) =
          Classical.choose (hsurj D₂.val D₂.property) :=
        congrArg Subtype.val hD
      exact h1.symm.trans (hv ▸ h2)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective g hginj
  have hM4 : 4 ≤ (centSet M).ncard :=
    four_le_of_hasCentralizerCount_of_not_isMulCommutative ⟨Set.toFinite _, rfl⟩ hM_non
  have htop_mem : (⊤ : Subgroup G) ∈ S :=
    ⟨1, M.one_mem, Subgroup.centralizer_eq_top_iff_subset.mpr
      (Set.singleton_subset_iff.mpr (one_mem _))⟩
  have hc1 := Set.ncard_sdiff_singleton_add_one htop_mem (Set.toFinite S)
  have hc2 := Set.ncard_sdiff_singleton_add_one hKv_mem (Set.toFinite (S \ {(⊤ : Subgroup G)}))
  omega

private lemma four_le_ncard_outside_of_mem_inf {G : Type*} [Group G] [Finite G]
    {x₀ u yᵢ : G} (hM_non : ¬ IsMulCommutative (Subgroup.centralizer ({x₀} : Set G)))
    (huM : u ∈ Subgroup.centralizer ({x₀} : Set G)) (huZ : u ∉ Subgroup.center G)
    (hyᵢM : yᵢ ∉ Subgroup.centralizer ({x₀} : Set G))
    (hyᵢu : yᵢ ∈ Subgroup.centralizer ({u} : Set G))
    (hT_ab : ∀ C ∈ ({C : Subgroup G | ∃ y : G,
        y ∉ Subgroup.centralizer ({x₀} : Set G) ∧ Subgroup.centralizer ({y} : Set G) = C}),
      IsMulCommutative C) :
    4 ≤ ({C : Subgroup G | ∃ y : G,
      y ∉ Subgroup.centralizer ({x₀} : Set G) ∧ Subgroup.centralizer ({y} : Set G) = C}).ncard := by
  set M := Subgroup.centralizer ({x₀} : Set G)
  set T : Set (Subgroup G) :=
    {C : Subgroup G | ∃ y : G, y ∉ M ∧ Subgroup.centralizer ({y} : Set G) = C}
  set K := Subgroup.centralizer ({u} : Set G)
  set T₀ : Set (Subgroup G) := {C ∈ T | C ≤ K}
  set T₁ : Set (Subgroup G) := T \ T₀
  have hM_ne : M ≠ ⊤ := fun htop ↦ hyᵢM (htop ▸ Subgroup.mem_top yᵢ)
  have hK_ne : K ≠ ⊤ := centralizer_ne_top_iff.mpr huZ
  have hx₀K : x₀ ∈ K := Subgroup.mem_centralizer_singleton_iff.mpr
    (Subgroup.mem_centralizer_singleton_iff.mp huM).symm
  have hCᵢ_mem : Subgroup.centralizer ({yᵢ} : Set G) ∈ T := ⟨yᵢ, hyᵢM, rfl⟩
  have hC_le_K : ∀ {w : G}, w ∈ K → w ∉ M → Subgroup.centralizer ({w} : Set G) ≤ K :=
    fun {w} hwK hwM z hz ↦ by
      have hcomm := hT_ab _ ⟨w, hwM, rfl⟩
      have huCw : u ∈ Subgroup.centralizer ({w} : Set G) :=
        Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_centralizer_singleton_iff.mp hwK).symm
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (@mul_comm' _ _ hcomm ⟨z, hz⟩ ⟨u, huCw⟩))
  have hCᵢ_le_K : Subgroup.centralizer ({yᵢ} : Set G) ≤ K := hC_le_K hyᵢu hyᵢM
  have hT₀_ge2 : 2 ≤ T₀.ncard := by
    by_contra hlt
    have hpos : 0 < T₀.ncard := (Set.ncard_pos (Set.toFinite T₀)).mpr ⟨_, hCᵢ_mem, hCᵢ_le_K⟩
    obtain ⟨D, hD⟩ := Set.ncard_eq_one.mp (by omega : T₀.ncard = 1)
    have hT₀_eq : T₀ = {Subgroup.centralizer ({yᵢ} : Set G)} := by
      have hmem : Subgroup.centralizer ({yᵢ} : Set G) ∈ ({D} : Set (Subgroup G)) :=
        hD ▸ ⟨hCᵢ_mem, hCᵢ_le_K⟩
      rwa [Set.mem_singleton_iff.mp hmem]
    have hKM_ne : M.subgroupOf K ≠ ⊤ := fun htop ↦
      hyᵢM (Subgroup.mem_subgroupOf.mp (htop.symm ▸ Subgroup.mem_top (⟨yᵢ, hyᵢu⟩ : K)))
    have hKCᵢ_ne : (Subgroup.centralizer ({yᵢ} : Set G)).subgroupOf K ≠ ⊤ := fun htop ↦ by
      have hx₀Cᵢ : x₀ ∈ Subgroup.centralizer ({yᵢ} : Set G) :=
        Subgroup.mem_subgroupOf.mp (htop.symm ▸ Subgroup.mem_top (⟨x₀, hx₀K⟩ : K))
      exact hyᵢM (Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_singleton_iff.mp hx₀Cᵢ).symm)
    obtain ⟨⟨w, hwK⟩, hwM, hwCᵢ⟩ := not_union_two_proper_subgroups hKM_ne hKCᵢ_ne
    have hCw_eq : Subgroup.centralizer ({w} : Set G) = Subgroup.centralizer ({yᵢ} : Set G) :=
      Set.mem_singleton_iff.mp (hT₀_eq ▸ ⟨⟨w, hwM, rfl⟩, hC_le_K hwK hwM⟩)
    exact hwCᵢ (Subgroup.mem_subgroupOf.mpr
      (hCw_eq ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  have hT₁_ne : T₁.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨g, hgM, hgK⟩ := not_union_two_proper_subgroups hM_ne hK_ne
    have hmem : Subgroup.centralizer ({g} : Set G) ∈ T₀ := by
      by_contra hnot; exact Set.eq_empty_iff_forall_notMem.mp hemp _ ⟨⟨g, hgM, rfl⟩, hnot⟩
    exact hgK (hmem.2 (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  have hT₁_ge2 : 2 ≤ T₁.ncard := by
    by_contra hlt
    have hpos : 0 < T₁.ncard := (Set.ncard_pos (Set.toFinite T₁)).mpr hT₁_ne
    obtain ⟨C', hC'_eq⟩ := Set.ncard_eq_one.mp (by omega : T₁.ncard = 1)
    obtain ⟨y', hy'M, rfl⟩ := (hC'_eq ▸ Set.mem_singleton C' : C' ∈ T₁).1
    have hC'_ne : Subgroup.centralizer ({y'} : Set G) ≠ ⊤ := fun htop ↦ hy'M <|
      Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_singleton_iff.mp (htop ▸ Subgroup.mem_top x₀)).symm
    have hcov : ∀ g : G, g ∈ M ∨ g ∈ K ∨ g ∈ Subgroup.centralizer ({y'} : Set G) := fun g ↦ by
      by_cases hgM : g ∈ M
      · exact Or.inl hgM
      · by_cases hmem₀ : Subgroup.centralizer ({g} : Set G) ∈ T₀
        · exact Or.inr (Or.inl (hmem₀.2 (Subgroup.mem_centralizer_singleton_iff.mpr rfl)))
        · have hmem₁ : Subgroup.centralizer ({g} : Set G) ∈ T₁ := ⟨⟨g, hgM, rfl⟩, hmem₀⟩
          rw [hC'_eq, Set.mem_singleton_iff] at hmem₁
          exact Or.inr (Or.inr (hmem₁ ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl))
    have hx₀_not_C' : x₀ ∉ Subgroup.centralizer ({y'} : Set G) := fun h ↦ hy'M <|
      Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_singleton_iff.mp h).symm
    exact hM_non (isMulCommutative_of_union_three_proper_subgroups hM_ne hK_ne hC'_ne hcov
      (Subgroup.mem_centralizer_singleton_iff.mpr rfl) hx₀_not_C'
      (fun a ha ↦ (Subgroup.mem_centralizer_singleton_iff.mp ha).symm)
      (hT_ab _ ⟨y', hy'M, rfl⟩))
  have hsub : T₀ ⊆ T := fun _ h ↦ h.1
  have hsum := Set.ncard_union_eq (disjoint_sdiff_self_right : Disjoint T₀ (T \ T₀))
    (Set.toFinite T₀) (Set.toFinite T₁)
  rw [Set.union_sdiff_cancel hsub] at hsum
  change T.ncard = T₀.ncard + T₁.ncard at hsum
  omega

private lemma card_mul_le_of_inf_eq_bot {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hAB : A ⊓ B = ⊥) : Nat.card ↥A * Nat.card ↥B ≤ Nat.card G := by
  let f : ↥A × ↥B → G := fun p ↦ (p.1 : G) * (p.2 : G)
  have hinj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    change (a₁ : G) * (b₁ : G) = (a₂ : G) * (b₂ : G) at h
    have hrel : (a₂ : G)⁻¹ * (a₁ : G) = (b₂ : G) * (b₁ : G)⁻¹ := by
      calc (a₂ : G)⁻¹ * (a₁ : G) = (a₂ : G)⁻¹ * ((a₁ : G) * (b₁ : G)) * (b₁ : G)⁻¹ := by group
        _ = (a₂ : G)⁻¹ * ((a₂ : G) * (b₂ : G)) * (b₁ : G)⁻¹ := by rw [h]
        _ = (b₂ : G) * (b₁ : G)⁻¹ := by group
    have hmem : (a₂ : G)⁻¹ * (a₁ : G) ∈ (⊥ : Subgroup G) := hAB ▸
      ⟨A.mul_mem (A.inv_mem a₂.property) a₁.property, hrel.symm ▸ B.mul_mem b₂.property
          (B.inv_mem b₁.property)⟩
    have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hmem)).symm
    subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective f hinj

private lemma four_le_natCard_quotient_center_of_not_isMulCommutative {G : Type*} [Group G]
    [Finite G] (hnon : ¬ IsMulCommutative G) : 4 ≤ Nat.card (G ⧸ Subgroup.center G) := by
  have hnc : ¬ IsCyclic (G ⧸ Subgroup.center G) := fun _ ↦
    hnon (isMulCommutative_of_isCyclic_quotient_center_self G)
  have hpos : 0 < Nat.card (G ⧸ Subgroup.center G) := Nat.card_pos
  by_contra hlt
  have hcases : Nat.card (G ⧸ Subgroup.center G) = 1 ∨
      Nat.card (G ⧸ Subgroup.center G) = 2 ∨ Nat.card (G ⧸ Subgroup.center G) = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · have : Subsingleton (G ⧸ Subgroup.center G) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hnc inferInstance
  · exact hnc (isCyclic_of_prime_card (hp := ⟨Nat.prime_two⟩) h2)
  · exact hnc (isCyclic_of_prime_card (hp := ⟨Nat.prime_three⟩) h3)

private lemma comap_map_quotientCenter_eq_self {G : Type*} [Group G] {H : Subgroup G}
    (hZH : Subgroup.center G ≤ H) :
    (H.map (QuotientGroup.mk' (Subgroup.center G))).comap (QuotientGroup.mk' (Subgroup.center G)) =
      H :=
  Subgroup.comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact hZH)

private lemma finite_isCAGroup_of_hasCentralizerCount_le_nine {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hG : HasCentralizerCount G n) (hn : n ≤ 9) : IsCAGroup G := by
  classical
  by_contra hnotCA
  let nonAbFin : Finset (Subgroup G) :=
    (Set.toFinite (centSet G)).toFinset.filter fun C : Subgroup G ↦ C ≠ ⊤ ∧ ¬ IsMulCommutative C
  have hne : nonAbFin.Nonempty := by
    rw [isCAGroup_iff] at hnotCA; push Not at hnotCA
    obtain ⟨x, hxZ, hxnon⟩ := hnotCA
    exact ⟨Subgroup.centralizer {x}, Finset.mem_filter.mpr
      ⟨(Set.toFinite _).mem_toFinset.mpr ⟨x, rfl⟩, centralizer_ne_top_iff.mpr hxZ, hxnon⟩⟩
  obtain ⟨M, hM_mem, _⟩ := nonAbFin.exists_max_image (fun C : Subgroup G ↦ Nat.card ↥C) hne
  obtain ⟨hM_cent, hM_ne, hM_non⟩ := Finset.mem_filter.mp hM_mem
  obtain ⟨x₀, rfl⟩ := (Set.toFinite (centSet G)).mem_toFinset.mp hM_cent
  set M := Subgroup.centralizer ({x₀} : Set G)
  have hx₀Z : x₀ ∉ Subgroup.center G := centralizer_ne_top_iff.mp hM_ne
  set S := centSetIn G M
  set T : Set (Subgroup G) :=
    {C : Subgroup G | ∃ y : G, y ∉ M ∧ Subgroup.centralizer ({y} : Set G) = C}
  have hdisj : Disjoint S T := Set.disjoint_left.mpr fun C hCS hCT ↦ by
    obtain ⟨m, hmM, rfl⟩ := hCS; obtain ⟨y, hyM, hyEq⟩ := hCT
    have hx₀_in : x₀ ∈ Subgroup.centralizer ({m} : Set G) :=
      Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_singleton_iff.mp hmM).symm
    exact hyM (Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp (hyEq.symm ▸ hx₀_in)).symm)
  have hunion : S ∪ T = centSet G := by
    ext C; simp only [Set.mem_union, S, T, mem_centSetIn_iff, mem_centSet_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩) (fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩),
      fun ⟨x, hx⟩ ↦ by
        by_cases hxM : x ∈ M
        · exact Or.inl ⟨x, hxM, hx⟩
        · exact Or.inr ⟨x, hxM, hx⟩⟩
  have hST_sum : S.ncard + T.ncard = n := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite S) (Set.toFinite T), hunion, hG.2]
  have hZM_lt : (Subgroup.center G).subgroupOf M < Subgroup.center M := by
    refine lt_of_le_of_ne (fun ⟨a, _⟩ ha ↦ Subgroup.mem_center_iff.mpr fun b ↦
      Subtype.ext (Subgroup.mem_center_iff.mp ha b.val)) fun heq ↦ hx₀Z ?_
    have hx₀ZM : (⟨x₀, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ : M) ∈ Subgroup.center M :=
      Subgroup.mem_center_iff.mpr fun m ↦
        Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp m.property)
    rw [← heq] at hx₀ZM; exact hx₀ZM
  have hS_ge5 : 5 ≤ S.ncard := by
    have h1 : (centSet M).ncard + 1 ≤ S.ncard :=
      ncard_centSet_add_one_le_centSetIn (Set.toFinite S) hZM_lt
    have h4 := four_le_of_hasCentralizerCount_of_not_isMulCommutative ⟨Set.toFinite _, rfl⟩ hM_non
    omega
  have hT_le4 : T.ncard ≤ 4 := by omega
  have hT_ab : ∀ C ∈ T, IsMulCommutative C :=
    abelian_outside_of_card_le_four hM_ne (Subgroup.center_le_centralizer _) hT_le4
  have hinf_M : ∀ C ∈ T, C ⊓ M = Subgroup.center G := fun C hCT ↦ by
    refine le_antisymm ?_ (le_inf
      (by obtain ⟨y, _, rfl⟩ := hCT; exact Subgroup.center_le_centralizer _)
      (Subgroup.center_le_centralizer _))
    intro u ⟨huC, huM⟩; by_contra huZ
    obtain ⟨yᵢ, hyᵢM, rfl⟩ := hCT
    have hyᵢu : yᵢ ∈ Subgroup.centralizer ({u} : Set G) :=
      Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_singleton_iff.mp huC).symm
    have hS6 : 6 ≤ S.ncard := six_le_ncard_centSetIn_of_mem_inf hM_non huM huZ hyᵢM hyᵢu
    have hT4 : 4 ≤ T.ncard := four_le_ncard_outside_of_mem_inf hM_non huM huZ hyᵢM hyᵢu hT_ab
    omega
  have hinf_T : ∀ C₁ ∈ T, ∀ C₂ ∈ T, C₁ ≠ C₂ → C₁ ⊓ C₂ = Subgroup.center G := by
    intro C₁ hC₁ C₂ hC₂ hne
    refine le_antisymm ?_ (le_inf
      (by obtain ⟨y, _, rfl⟩ := hC₁; exact Subgroup.center_le_centralizer _)
      (by obtain ⟨y, _, rfl⟩ := hC₂; exact Subgroup.center_le_centralizer _))
    intro w ⟨hw₁, hw₂⟩; by_contra hwZ
    have hwM : w ∉ M := fun hwM ↦ hwZ (hinf_M C₁ hC₁ ▸ ⟨hw₁, hwM⟩)
    have hCw_ab : IsMulCommutative (Subgroup.centralizer ({w} : Set G)) := hT_ab _ ⟨w, hwM, rfl⟩
    have hEq_of : ∀ C ∈ T, w ∈ C → C = Subgroup.centralizer ({w} : Set G) := fun C hCT hwC ↦ by
      obtain ⟨y, hyM, rfl⟩ := hCT
      have hCab := hT_ab _ ⟨y, hyM, rfl⟩
      exact le_antisymm
        (fun z hz ↦ Subgroup.mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (@mul_comm' _ _ hCab ⟨z, hz⟩ ⟨w, hwC⟩)))
        (fun z hz ↦ Subgroup.mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (@mul_comm' _ _ hCw_ab ⟨z, hz⟩
            ⟨y, Subgroup.mem_centralizer_singleton_iff.mpr
              (Subgroup.mem_centralizer_singleton_iff.mp hwC).symm⟩)))
    exact hne ((hEq_of C₁ hC₁ hw₁).trans (hEq_of C₂ hC₂ hw₂).symm)
  let π := QuotientGroup.mk' (Subgroup.center G)
  let Q := G ⧸ Subgroup.center G
  let _ := Fintype.ofFinite Q
  let Mbar : Subgroup Q := M.map π
  let Tfin : Finset (Subgroup G) := (Set.toFinite T).toFinset
  have hmap_inf_bot : ∀ {A B : Subgroup G}, Subgroup.center G ≤ A → Subgroup.center G ≤ B →
      A ⊓ B = Subgroup.center G → A.map π ⊓ B.map π = ⊥ := fun {A B} hZA hZB hinf ↦ by
    ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hmem : ∀ {H : Subgroup G}, Subgroup.center G ≤ H → (π g ∈ H.map π ↔ g ∈ H) :=
      fun {H} hZH ↦ by
        change g ∈ (H.map π).comap π ↔ g ∈ H
        rw [comap_map_quotientCenter_eq_self hZH]
    change π g ∈ A.map π ∧ π g ∈ B.map π ↔ π g ∈ (⊥ : Subgroup Q)
    rw [hmem hZA, hmem hZB, Subgroup.mem_bot, ← Subgroup.mem_inf, hinf, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
  have hMC_bot : ∀ C ∈ Tfin, Mbar ⊓ C.map π = ⊥ := fun C hC ↦ by
    obtain ⟨y, hyM, rfl⟩ := (Set.toFinite T).mem_toFinset.mp hC
    exact hmap_inf_bot (Subgroup.center_le_centralizer _) (Subgroup.center_le_centralizer _)
      (inf_comm (Subgroup.centralizer {y}) M ▸ hinf_M _ ⟨y, hyM, rfl⟩)
  have hCC_bot : ∀ C₁ ∈ Tfin, ∀ C₂ ∈ Tfin, C₁ ≠ C₂ → C₁.map π ⊓ C₂.map π = ⊥ :=
    fun C₁ h₁ C₂ h₂ hne ↦ by
      obtain ⟨y₁, hy₁, rfl⟩ := (Set.toFinite T).mem_toFinset.mp h₁
      obtain ⟨y₂, hy₂, rfl⟩ := (Set.toFinite T).mem_toFinset.mp h₂
      exact hmap_inf_bot (Subgroup.center_le_centralizer _) (Subgroup.center_le_centralizer _)
        (hinf_T _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hne)
  let fib (C : Subgroup G) : Finset Q := Finset.univ.filter fun q : Q ↦ q ∈ C.map π ∧ q ≠ 1
  let diffM : Finset Q := Finset.univ.filter fun q : Q ↦ q ∉ Mbar
  have hbiU : Tfin.biUnion fib = diffM := by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, fib, diffM]
    refine ⟨fun ⟨C, hC, hqC, hq1⟩ hqM ↦ hq1 (Subgroup.mem_bot.mp (hMC_bot C hC ▸ ⟨hqM, hqC⟩)),
      fun hqM ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hgM : g ∉ M := fun hg ↦ hqM (Subgroup.mem_map_of_mem π hg)
    have hgZ : g ∉ Subgroup.center G := fun hz ↦ hgM (Subgroup.center_le_centralizer _ hz)
    exact ⟨Subgroup.centralizer {g}, (Set.toFinite T).mem_toFinset.mpr ⟨g, hgM, rfl⟩,
      Subgroup.mem_map_of_mem π (Subgroup.mem_centralizer_singleton_iff.mpr rfl),
      fun h1 ↦ hgZ ((QuotientGroup.eq_one_iff g).mp h1)⟩
  have hfib_disj : (Tfin : Set (Subgroup G)).PairwiseDisjoint fib := fun C₁ h₁ C₂ h₂ hne ↦
    Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
      obtain ⟨hqC₁, hq1⟩ := (Finset.mem_filter.mp hq₁).2
      obtain ⟨hqC₂, _⟩ := (Finset.mem_filter.mp hq₂).2
      exact hq1 (Subgroup.mem_bot.mp (hCC_bot C₁ h₁ C₂ h₂ hne ▸ ⟨hqC₁, hqC₂⟩))
  have hdiffM_card : diffM.card = Nat.card Q - Nat.card ↥Mbar := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q))
      (p := fun q : Q ↦ q ∈ Mbar)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_filter_mem_subgroup] at hpart
    change (Finset.univ.filter fun q : Q ↦ q ∉ Mbar).card = Nat.card Q - Nat.card ↥Mbar; omega
  have hsum_eq : Nat.card Q - Nat.card ↥Mbar = ∑ C ∈ Tfin, (Nat.card ↥(C.map π) - 1) := by
    have h := congrArg Finset.card hbiU
    rw [Finset.card_biUnion hfib_disj, hdiffM_card] at h
    exact h.symm.trans (Finset.sum_congr rfl fun C _ ↦ card_filter_mem_subgroup_ne_one (C.map π))
  have hmul_sum : Nat.card ↥Mbar * (Nat.card Q - Nat.card ↥Mbar) ≤
      Tfin.card * (Nat.card Q - Nat.card ↥Mbar) := by
    calc Nat.card ↥Mbar * (Nat.card Q - Nat.card ↥Mbar)
        = ∑ C ∈ Tfin, Nat.card ↥Mbar * (Nat.card ↥(C.map π) - 1) := by
          rw [hsum_eq, Finset.mul_sum]
      _ ≤ ∑ _C ∈ Tfin, (Nat.card Q - Nat.card ↥Mbar) := Finset.sum_le_sum fun C hC ↦ by
          have hle : Nat.card ↥Mbar * Nat.card ↥(C.map π) ≤ Nat.card Q :=
            card_mul_le_of_inf_eq_bot (hMC_bot C hC)
          rw [Nat.mul_sub, mul_one]; exact Nat.sub_le_sub_right hle _
      _ = Tfin.card * (Nat.card Q - Nat.card ↥Mbar) := by simp
  have hMbar_lt : Nat.card ↥Mbar < Nat.card Q := by
    have hMbar_ne : Mbar ≠ ⊤ := fun htop ↦ hM_ne <| by
      have hc := congrArg (Subgroup.comap π) htop
      rwa [comap_map_quotientCenter_eq_self (Subgroup.center_le_centralizer _),
        Subgroup.comap_top] at hc
    exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card Mbar))
      fun heq ↦ hMbar_ne (Subgroup.eq_top_of_card_eq Mbar heq)
  have hMbar_le4 : Nat.card ↥Mbar ≤ 4 := by
    have hle := Nat.le_of_mul_le_mul_right hmul_sum (Nat.sub_pos_of_lt hMbar_lt)
    have hTc : Tfin.card = T.ncard := by
      rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (Set.Finite.coe_toFinset _)
    omega
  have hMbar_ge8 : 8 ≤ Nat.card ↥Mbar := by
    have hcard_Mbar : Nat.card ↥Mbar = Nat.card (M ⧸ (Subgroup.center G).subgroupOf M) := by
      have h := Nat.card_congr (QuotientGroup.quotientKerEquivRange (π.comp M.subtype)).toEquiv
      have hker : (π.comp M.subtype).ker = (Subgroup.center G).subgroupOf M := by
        ext ⟨m, _⟩; simp [π, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
      have hrange : (π.comp M.subtype).range = Mbar := by ext q; simp [π, Mbar, Subgroup.mem_map]
      rw [hker, hrange] at h; exact h.symm
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ((Subgroup.center G).subgroupOf M)
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center M)
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (((Subgroup.center G).subgroupOf M).subgroupOf (Subgroup.center M))
    have hsub_eq : Nat.card ↥(((Subgroup.center G).subgroupOf M).subgroupOf (Subgroup.center M)) =
        Nat.card ↥((Subgroup.center G).subgroupOf M) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZM_lt.le).toEquiv
    have h4 := four_le_natCard_quotient_center_of_not_isMulCommutative hM_non
    have h2' : 2 ≤ Nat.card (Subgroup.center M ⧸
        ((Subgroup.center G).subgroupOf M).subgroupOf (Subgroup.center M)) := by
      by_contra hlt
      have hpos : 0 < Nat.card (Subgroup.center M ⧸
          ((Subgroup.center G).subgroupOf M).subgroupOf (Subgroup.center M)) := Nat.card_pos
      have h1' : Nat.card (Subgroup.center M ⧸
          ((Subgroup.center G).subgroupOf M).subgroupOf (Subgroup.center M)) = 1 := by omega
      rw [h1', one_mul, hsub_eq] at h3
      exact hZM_lt.ne (Subgroup.eq_of_le_of_card_ge hZM_lt.le h3.le)
    rw [hsub_eq] at h3
    have hprod : Nat.card ↥Mbar = Nat.card (M ⧸ Subgroup.center M) *
        Nat.card (Subgroup.center M ⧸
          ((Subgroup.center G).subgroupOf M).subgroupOf (Subgroup.center M)) := by
      have hm : Nat.card (M ⧸ (Subgroup.center G).subgroupOf M) *
          Nat.card ↥((Subgroup.center G).subgroupOf M) =
          (Nat.card (M ⧸ Subgroup.center M) *
            Nat.card (Subgroup.center M ⧸
              ((Subgroup.center G).subgroupOf M).subgroupOf (Subgroup.center M))) *
          Nat.card ↥((Subgroup.center G).subgroupOf M) := by rw [← h1, h2, h3, mul_assoc]
      exact hcard_Mbar.trans (Nat.mul_right_cancel Nat.card_pos hm)
    rw [hprod]; nlinarith
  omega

/-- **Universal CA-rigidity for $n \le 9$**: every group (finite or infinite) with at most `9`
element centralizers is a CA-group. -/
theorem isCAGroup_of_hasCentralizerCount_le_nine {G : Type*} [Group G] {n : ℕ}
    (hG : HasCentralizerCount G n) (hn : n ≤ 9) : IsCAGroup G := by
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hG.1
  exact hiso.isCAGroup_iff.mpr
    (finite_isCAGroup_of_hasCentralizerCount_le_nine (hiso.hasCentralizerCount_iff.mp hG) hn)

end SmallCountCARigidity

/-! ### 2. Central-Quotient Partition Arithmetic and Elimination Criteria -/

section QuotientPartition

/-- The set of images in `G ⧸ Subgroup.center G` of all proper element centralizers of `G`. -/
def quotientCentSet (G : Type*) [Group G] : Set (Subgroup (G ⧸ Subgroup.center G)) :=
  (fun C : Subgroup G ↦ C.map (QuotientGroup.mk' (Subgroup.center G))) ''
    (centSet G \ {(⊤ : Subgroup G)})

/-- Definitional unfolding of `Group.quotientCentSet`. -/
theorem quotientCentSet_def (G : Type*) [Group G] :
    quotientCentSet G =
      (fun C : Subgroup G ↦ C.map (QuotientGroup.mk' (Subgroup.center G))) ''
        (centSet G \ {(⊤ : Subgroup G)}) := by rfl

/-- Membership characterization for `Group.quotientCentSet`. -/
@[simp, grind =]
theorem mem_quotientCentSet_iff {G : Type*} [Group G] {H : Subgroup (G ⧸ Subgroup.center G)} :
    H ∈ quotientCentSet G ↔
      ∃ C ∈ centSet G, C ≠ ⊤ ∧ C.map (QuotientGroup.mk' (Subgroup.center G)) = H := by
  simp [quotientCentSet_def]

private lemma map_quotientCenter_injOn {G : Type*} [Group G] :
    Set.InjOn (fun C : Subgroup G ↦ C.map (QuotientGroup.mk' (Subgroup.center G))) (centSet G) := by
  intro C₁ hC₁ C₂ hC₂ hEq
  obtain ⟨x₁, rfl⟩ := hC₁; obtain ⟨x₂, rfl⟩ := hC₂
  have hc := congrArg (Subgroup.comap (QuotientGroup.mk' (Subgroup.center G))) hEq
  rwa [comap_map_quotientCenter_eq_self (Subgroup.center_le_centralizer _),
    comap_map_quotientCenter_eq_self (Subgroup.center_le_centralizer _)] at hc

/-- For any `n`-centralizer group `G`, `Group.quotientCentSet G` is finite of cardinality
`n - 1`. -/
theorem ncard_quotientCentSet_eq_sub_one {G : Type*} [Group G] {n : ℕ}
    (hG : HasCentralizerCount G n) :
    (quotientCentSet G).Finite ∧ (quotientCentSet G).ncard = n - 1 := by
  have hP_fin : (centSet G \ {(⊤ : Subgroup G)}).Finite := hG.1.sdiff
  have hP_card : (centSet G \ {(⊤ : Subgroup G)}).ncard = n - 1 := by
    have h1 := Set.ncard_sdiff_singleton_add_one (top_mem_centSet (G := G)) hG.1
    rw [hG.2] at h1; omega
  refine ⟨hP_fin.image _, ?_⟩
  rw [quotientCentSet_def, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.Set.imageOfInjOn _ _ (map_quotientCenter_injOn.mono Set.sdiff_subset)),
    Nat.card_coe_set_eq, hP_card]

/-- In a CA-group `G`, every subgroup `H ∈ Group.quotientCentSet G` is commutative. -/
theorem isMulCommutative_of_mem_quotientCentSet {G : Type*} [Group G] (hCA : IsCAGroup G)
    {H : Subgroup (G ⧸ Subgroup.center G)} (hH : H ∈ quotientCentSet G) :
    IsMulCommutative H := by
  obtain ⟨C, ⟨x, rfl⟩, hne, rfl⟩ := mem_quotientCentSet_iff.mp hH
  have : IsMulCommutative (Subgroup.centralizer ({x} : Set G)) :=
    hCA x (centralizer_ne_top_iff.mp hne)
  exact Subgroup.map_isMulCommutative _ _

/-- In a group `G` with finite central quotient, every `H ∈ Group.quotientCentSet G` satisfies
`2 ≤ Nat.card H`, `Nat.card H < Nat.card (G ⧸ Subgroup.center G)`, and
`Nat.card H ∣ Nat.card (G ⧸ Subgroup.center G)`. -/
theorem card_bounds_of_mem_quotientCentSet {G : Type*} [Group G]
    [Finite (G ⧸ Subgroup.center G)] {H : Subgroup (G ⧸ Subgroup.center G)}
    (hH : H ∈ quotientCentSet G) :
    2 ≤ Nat.card ↥H ∧ Nat.card ↥H < Nat.card (G ⧸ Subgroup.center G) ∧
      Nat.card ↥H ∣ Nat.card (G ⧸ Subgroup.center G) := by
  obtain ⟨C, ⟨x, rfl⟩, hne, rfl⟩ := mem_quotientCentSet_iff.mp hH
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hxZ : x ∉ Subgroup.center G := centralizer_ne_top_iff.mp hne
  have hne_bot : (Subgroup.centralizer ({x} : Set G)).map π ≠ ⊥ := fun hbot ↦ hxZ <| by
    have h1 : π x ∈ (⊥ : Subgroup (G ⧸ Subgroup.center G)) :=
      hbot ▸ Subgroup.mem_map_of_mem π (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp h1)
  have hne_top : (Subgroup.centralizer ({x} : Set G)).map π ≠ ⊤ := fun htop ↦ hne <| by
    have hc := congrArg (Subgroup.comap π) htop
    rwa [comap_map_quotientCenter_eq_self (Subgroup.center_le_centralizer _),
      Subgroup.comap_top] at hc
  have h1lt : 1 < Nat.card ↥((Subgroup.centralizer ({x} : Set G)).map π) :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot _).mpr hne_bot)
  have hdvd : Nat.card ↥((Subgroup.centralizer ({x} : Set G)).map π) ∣
      Nat.card (G ⧸ Subgroup.center G) := Subgroup.card_subgroup_dvd_card _
  have hlt : Nat.card ↥((Subgroup.centralizer ({x} : Set G)).map π) <
      Nat.card (G ⧸ Subgroup.center G) :=
    lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hdvd) fun heq ↦
      hne_top (Subgroup.eq_top_of_card_eq _ heq)
  exact ⟨h1lt, hlt, hdvd⟩

/-- In a CA-group `G`, distinct members of `Group.quotientCentSet G` intersect trivially. -/
theorem pairwise_inf_eq_bot_quotientCentSet {G : Type*} [Group G] (hCA : IsCAGroup G) :
    (quotientCentSet G).Pairwise fun H₁ H₂ ↦ H₁ ⊓ H₂ = ⊥ := by
  intro H₁ hH₁ H₂ hH₂ hne
  obtain ⟨C₁, ⟨x₁, rfl⟩, hne₁, rfl⟩ := mem_quotientCentSet_iff.mp hH₁
  obtain ⟨C₂, ⟨x₂, rfl⟩, hne₂, rfl⟩ := mem_quotientCentSet_iff.mp hH₂
  let π := QuotientGroup.mk' (Subgroup.center G)
  refine eq_bot_iff.mpr fun q ⟨hq₁, hq₂⟩ ↦ Subgroup.mem_bot.mpr ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  by_contra hq1
  have hgZ : g ∉ Subgroup.center G := fun hz ↦ hq1 ((QuotientGroup.eq_one_iff g).mpr hz)
  have hlift : ∀ {x : G}, π g ∈ (Subgroup.centralizer ({x} : Set G)).map π →
      g ∈ Subgroup.centralizer ({x} : Set G) := fun {x} hg ↦ by
    change g ∈ ((Subgroup.centralizer ({x} : Set G)).map π).comap π at hg
    rwa [comap_map_quotientCenter_eq_self (Subgroup.center_le_centralizer _)] at hg
  have hF := IsFGroup.of_isCAGroup hCA
  have hEq : ∀ {x : G}, x ∉ Subgroup.center G → g ∈ Subgroup.centralizer ({x} : Set G) →
      Subgroup.centralizer ({x} : Set G) = Subgroup.centralizer ({g} : Set G) := fun {x} hxZ hgx ↦
    hF.centralizer_eq_of_le hxZ hgZ fun z hz ↦ Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (@mul_comm' _ _ (hCA x hxZ) ⟨z, hz⟩ ⟨g, hgx⟩))
  exact hne (congrArg (Subgroup.map π)
    ((hEq (centralizer_ne_top_iff.mp hne₁) (hlift hq₁)).trans
      (hEq (centralizer_ne_top_iff.mp hne₂) (hlift hq₂)).symm))

/-- `Group.quotientCentSet G` is invariant under conjugation by `G ⧸ Subgroup.center G`. -/
theorem conj_smul_mem_quotientCentSet {G : Type*} [Group G] (g : G ⧸ Subgroup.center G)
    {H : Subgroup (G ⧸ Subgroup.center G)} (hH : H ∈ quotientCentSet G) :
    MulAut.conj g • H ∈ quotientCentSet G := by
  obtain ⟨C, ⟨x, rfl⟩, hne, rfl⟩ := mem_quotientCentSet_iff.mp hH
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  let π := QuotientGroup.mk' (Subgroup.center G)
  have haxZ : a * x * a⁻¹ ∉ Subgroup.center G := fun hZ ↦
    (centralizer_ne_top_iff.mp hne) (Subgroup.mem_center_iff.mpr fun b ↦ by
      have hc := Subgroup.mem_center_iff.mp hZ (a * b * a⁻¹)
      calc b * x = a⁻¹ * ((a * b * a⁻¹) * (a * x * a⁻¹)) * a := by group
        _ = a⁻¹ * ((a * x * a⁻¹) * (a * b * a⁻¹)) * a := by rw [hc]
        _ = x * b := by group)
  refine mem_quotientCentSet_iff.mpr ⟨Subgroup.centralizer {a * x * a⁻¹}, ⟨_, rfl⟩,
    centralizer_ne_top_iff.mpr haxZ, ?_⟩
  ext q
  simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
    MulAut.conj_inv_apply, Subgroup.mem_centralizer_singleton_iff]
  refine ⟨fun ⟨u, hu, huq⟩ ↦ ⟨a⁻¹ * u * a, ?_, ?_⟩, fun ⟨u, hu, huq⟩ ↦ ⟨a * u * a⁻¹, ?_, ?_⟩⟩
  · calc (a⁻¹ * u * a) * x = a⁻¹ * (u * (a * x * a⁻¹)) * a := by group
      _ = a⁻¹ * ((a * x * a⁻¹) * u) * a := by rw [hu]
      _ = x * (a⁻¹ * u * a) := by group
  · change π (a⁻¹ * u * a) = (π a)⁻¹ * q * π a; rw [map_mul, map_mul, map_inv, huq]
  · calc (a * u * a⁻¹) * (a * x * a⁻¹) = a * (u * x) * a⁻¹ := by group
      _ = a * (x * u) * a⁻¹ := by rw [hu]
      _ = (a * x * a⁻¹) * (a * u * a⁻¹) := by group
  · change π (a * u * a⁻¹) = q
    rw [map_mul, map_mul, map_inv, huq, QuotientGroup.mk'_apply]; group

private lemma exists_mem_quotientCentSet_of_ne_one {G : Type*} [Group G]
    {q : G ⧸ Subgroup.center G} (hq : q ≠ 1) : ∃ H ∈ quotientCentSet G, q ∈ H := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hgZ : g ∉ Subgroup.center G := fun hz ↦ hq ((QuotientGroup.eq_one_iff g).mpr hz)
  exact ⟨(Subgroup.centralizer {g}).map (QuotientGroup.mk' (Subgroup.center G)),
    mem_quotientCentSet_iff.mpr ⟨_, ⟨g, rfl⟩, centralizer_ne_top_iff.mpr hgZ, rfl⟩,
    Subgroup.mem_map_of_mem _ (Subgroup.mem_centralizer_singleton_iff.mpr rfl)⟩

/-- **Exact CA-partition equation**: for a finite CA-group `G` with `HasCentralizerCount G n` and
`4 ≤ n`, letting `A` be the finset of `Group.quotientCentSet G`,
`Nat.card (G ⧸ Subgroup.center G) + (n - 2) = ∑ H ∈ A, Nat.card H`. -/
theorem sum_natCard_quotientCentSet_eq {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hCA : IsCAGroup G) (hG : HasCentralizerCount G n) (hn : 4 ≤ n) :
    Nat.card (G ⧸ Subgroup.center G) + (n - 2) =
      ∑ H ∈ (ncard_quotientCentSet_eq_sub_one hG).1.toFinset, Nat.card ↥H := by
  classical
  let Q := G ⧸ Subgroup.center G
  let _ := Fintype.ofFinite Q
  let A := (ncard_quotientCentSet_eq_sub_one hG).1.toFinset
  have hA_card : A.card = n - 1 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact (ncard_quotientCentSet_eq_sub_one hG).2
  let fib (H : Subgroup Q) : Finset Q := Finset.univ.filter fun q : Q ↦ q ∈ H ∧ q ≠ 1
  have hbiU : A.biUnion fib = Finset.univ.filter fun q : Q ↦ q ≠ 1 := by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, fib, A,
      Set.Finite.mem_toFinset]
    exact ⟨fun ⟨_, _, _, hq1⟩ ↦ hq1,
      fun hq1 ↦ let ⟨H, hH, hqH⟩ := exists_mem_quotientCentSet_of_ne_one hq1; ⟨H, hH, hqH, hq1⟩⟩
  have hdisj : (A : Set (Subgroup Q)).PairwiseDisjoint fib := fun H₁ h₁ H₂ h₂ hne ↦
    Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
      obtain ⟨hqH₁, hq1⟩ := (Finset.mem_filter.mp hq₁).2
      obtain ⟨hqH₂, _⟩ := (Finset.mem_filter.mp hq₂).2
      exact hq1 (Subgroup.mem_bot.mp (pairwise_inf_eq_bot_quotientCentSet hCA
        ((Set.Finite.mem_toFinset _).mp h₁) ((Set.Finite.mem_toFinset _).mp h₂) hne ▸
        ⟨hqH₁, hqH₂⟩))
  have hne1_card : (Finset.univ.filter fun q : Q ↦ q ≠ 1).card = Nat.card Q - 1 := by
    simpa [Subgroup.card_top] using card_filter_mem_subgroup_ne_one (⊤ : Subgroup Q)
  have hsum := congrArg Finset.card hbiU
  rw [Finset.card_biUnion hdisj, hne1_card] at hsum
  have hsum_eq : Nat.card Q - 1 = ∑ H ∈ A, (Nat.card ↥H - 1) :=
    hsum.symm.trans (Finset.sum_congr rfl fun H _ ↦ card_filter_mem_subgroup_ne_one H)
  have hsum_add : (∑ H ∈ A, (Nat.card ↥H - 1)) + A.card = ∑ H ∈ A, Nat.card ↥H := by
    calc (∑ H ∈ A, (Nat.card ↥H - 1)) + A.card
        = ∑ H ∈ A, ((Nat.card ↥H - 1) + 1) := by rw [Finset.sum_add_distrib, Finset.sum_const,
            smul_eq_mul, mul_one]
      _ = ∑ H ∈ A, Nat.card ↥H := Finset.sum_congr rfl fun H hH ↦
            Nat.sub_add_cancel (by
              have := (card_bounds_of_mem_quotientCentSet ((Set.Finite.mem_toFinset _).mp hH)).1
              omega)
  have hQ_pos : 1 ≤ Nat.card Q := Nat.card_pos
  rw [← hsum_eq, hA_card] at hsum_add
  change Nat.card Q + (n - 2) = ∑ H ∈ A, Nat.card ↥H
  omega

/-- **Maximal-component arithmetic for CA-groups**: for a finite CA-group `G` with
`HasCentralizerCount G n` (`4 ≤ n`), there is a largest subgroup `H₁ ∈ Group.quotientCentSet G` of
order `a₁ := Nat.card H₁` with complementary factor `r₁ := Nat.card (G ⧸ Z(G)) / a₁` satisfying
`q = a₁ * r₁`, `2 ≤ a₁`, `2 ≤ r₁`, `a₁ ≤ n - 2`, `r₁ ≤ n - 2`, `∀ H ≠ H₁, Nat.card H ≤ r₁`,
and `q + (n - 2) ≤ (n - 1) * a₁`. -/
theorem exists_max_natCard_quotientCentSet {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hCA : IsCAGroup G) (hG : HasCentralizerCount G n) (hn : 4 ≤ n) :
    ∃ H₁ ∈ quotientCentSet G,
      let q := Nat.card (G ⧸ Subgroup.center G)
      let a₁ := Nat.card ↥H₁
      let r₁ := q / a₁
      q = a₁ * r₁ ∧ 2 ≤ a₁ ∧ 2 ≤ r₁ ∧ a₁ ≤ n - 2 ∧ r₁ ≤ n - 2 ∧
        (∀ H ∈ quotientCentSet G, Nat.card ↥H ≤ a₁) ∧
        (∀ H ∈ quotientCentSet G, H ≠ H₁ → Nat.card ↥H ≤ r₁) ∧
        q + (n - 2) ≤ (n - 1) * a₁ := by
  classical
  let Q := G ⧸ Subgroup.center G
  let A := (ncard_quotientCentSet_eq_sub_one hG).1.toFinset
  have hA_card : A.card = n - 1 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact (ncard_quotientCentSet_eq_sub_one hG).2
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨H₁, hH₁A, hH₁_max⟩ := A.exists_max_image (fun H : Subgroup Q ↦ Nat.card ↥H) hA_ne
  have hH₁_mem : H₁ ∈ quotientCentSet G := (Set.Finite.mem_toFinset _).mp hH₁A
  obtain ⟨ha₁_ge2, ha₁_lt, ha₁_dvd⟩ := card_bounds_of_mem_quotientCentSet hH₁_mem
  set q := Nat.card (G ⧸ Subgroup.center G)
  set a₁ := Nat.card ↥H₁
  set r₁ := q / a₁
  have hq_eq : q = a₁ * r₁ := (Nat.mul_div_cancel' ha₁_dvd).symm
  have hr₁_ge2 : 2 ≤ r₁ := by nlinarith
  have hle_a₁ : ∀ H ∈ quotientCentSet G, Nat.card ↥H ≤ a₁ := fun H hH ↦
    hH₁_max H ((Set.Finite.mem_toFinset _).mpr hH)
  have hle_r₁ : ∀ H ∈ quotientCentSet G, H ≠ H₁ → Nat.card ↥H ≤ r₁ := fun H hH hne ↦ by
    have hmul : a₁ * Nat.card ↥H ≤ q :=
      card_mul_le_of_inf_eq_bot (pairwise_inf_eq_bot_quotientCentSet hCA hH₁_mem hH hne.symm)
    rw [hq_eq] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < a₁)
  have hsum := sum_natCard_quotientCentSet_eq hCA hG hn
  have herase_card : (A.erase H₁).card = n - 2 := by
    rw [Finset.card_erase_of_mem hH₁A, hA_card]; omega
  have hsum_split : q + (n - 2) = a₁ + ∑ H ∈ A.erase H₁, Nat.card ↥H := by
    rw [hsum, ← Finset.add_sum_erase _ _ hH₁A]
  have hsum_le_a₁ : q + (n - 2) ≤ (n - 1) * a₁ := by
    calc q + (n - 2) = ∑ H ∈ A, Nat.card ↥H := hsum
      _ ≤ ∑ _H ∈ A, a₁ := Finset.sum_le_sum fun H hH ↦ hH₁_max H hH
      _ = (n - 1) * a₁ := by rw [Finset.sum_const, hA_card, smul_eq_mul]
  have hr₁_le : r₁ ≤ n - 2 := by
    have h1 : a₁ * r₁ + (n - 2) ≤ (n - 1) * a₁ := hq_eq ▸ hsum_le_a₁
    by_contra hgt
    have hmul : (n - 1) * a₁ ≤ r₁ * a₁ := Nat.mul_le_mul_right a₁ (by omega)
    rw [mul_comm r₁ a₁] at hmul; omega
  have hsum_erase_le : ∑ H ∈ A.erase H₁, Nat.card ↥H ≤ (n - 2) * r₁ := by
    calc ∑ H ∈ A.erase H₁, Nat.card ↥H
        ≤ ∑ _H ∈ A.erase H₁, r₁ := Finset.sum_le_sum fun H hH ↦
            hle_r₁ H ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hH))
              (Finset.ne_of_mem_erase hH)
      _ = (n - 2) * r₁ := by rw [Finset.sum_const, herase_card, smul_eq_mul]
  have ha₁_le : a₁ ≤ n - 2 := by
    have h1 : a₁ * r₁ + (n - 2) ≤ a₁ + (n - 2) * r₁ := by omega
    have h2 : a₁ * (r₁ - 1) ≤ (n - 2) * (r₁ - 1) := by
      rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one]; omega
    exact Nat.le_of_mul_le_mul_right h2 (by omega : 0 < r₁ - 1)
  exact ⟨H₁, hH₁_mem, hq_eq, ha₁_ge2, hr₁_ge2, ha₁_le, hr₁_le, hle_a₁, hle_r₁, hsum_le_a₁⟩

private lemma factorization_eq_of_mul_not_dvd {n p k m : ℕ} (hp : p.Prime) (hn : n = p ^ k * m)
    (hm0 : m ≠ 0) (hndvd : ¬ p ∣ m) : n.factorization p = k := by
  rw [hn, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hndvd,
    add_zero]

private lemma sylow_card_of_mul_not_dvd {Q : Type*} [Group Q] [Finite Q] {p k m : ℕ}
    [Fact p.Prime] (P : Sylow p Q) (hcardQ : Nat.card Q = p ^ k * m) (hndvd : ¬ p ∣ m) :
    Nat.card ↥(P : Subgroup Q) = p ^ k := by
  have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcardQ; exact Nat.card_pos.ne' hcardQ
  rw [P.card_eq_multiplicity, factorization_eq_of_mul_not_dvd Fact.out hcardQ hm0 hndvd]

/-- A subgroup `H₁ ∈ Group.quotientCentSet G` that is the unique member of its cardinality is
normal in `G ⧸ Subgroup.center G`. -/
theorem normal_of_unique_natCard_quotientCentSet {G : Type*} [Group G]
    {H₁ : Subgroup (G ⧸ Subgroup.center G)} (hH₁ : H₁ ∈ quotientCentSet G)
    (huniq : ∀ H ∈ quotientCentSet G, Nat.card ↥H = Nat.card ↥H₁ → H = H₁) : H₁.Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  have hconj_mem := conj_smul_mem_quotientCentSet g hH₁
  have hsmul : MulAut.conj g • H₁ = H₁.map (MulAut.conj g).toMonoidHom := by
    ext y; simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      MulAut.smul_def, MulAut.conj_inv_apply]
    exact ⟨fun h ↦ ⟨g⁻¹ * y * g, h, by change g * (g⁻¹ * y * g) * g⁻¹ = y; group⟩,
      fun ⟨u, hu, huy⟩ ↦ huy ▸ by simpa [mul_assoc] using hu⟩
  have hcard : Nat.card ↥(MulAut.conj g • H₁) = Nat.card ↥H₁ := by
    rw [hsmul]
    exact (Nat.card_congr
      (Subgroup.equivMapOfInjective H₁ _ (MulAut.conj g).injective).toEquiv).symm
  have heq : MulAut.conj g • H₁ = H₁ := huniq _ hconj_mem hcard
  rw [← heq, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
  simpa [mul_assoc] using hx

/-- If `Group.quotientCentSet G` contains at least one Sylow `p`-subgroup of `G ⧸ Z(G)` (where
`|G ⧸ Z(G)| = p ^ k * m` with `¬ p ∣ m`), then it contains all of them, so the number of members
of order `p ^ k` equals `Nat.card (Sylow p (G ⧸ Subgroup.center G))`. -/
theorem card_filter_sylow_quotientCentSet_eq {G : Type*} [Group G] [Finite G] {n p k m : ℕ}
    [Fact p.Prime] (hG : HasCentralizerCount G n)
    (hcardQ : Nat.card (G ⧸ Subgroup.center G) = p ^ k * m) (hndvd : ¬ p ∣ m)
    (hne : (((ncard_quotientCentSet_eq_sub_one hG).1.toFinset).filter
      fun H : Subgroup (G ⧸ Subgroup.center G) ↦ Nat.card ↥H = p ^ k).Nonempty) :
    (((ncard_quotientCentSet_eq_sub_one hG).1.toFinset).filter
      fun H : Subgroup (G ⧸ Subgroup.center G) ↦ Nat.card ↥H = p ^ k).card =
      Nat.card (Sylow p (G ⧸ Subgroup.center G)) := by
  classical
  let Q := G ⧸ Subgroup.center G
  have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcardQ; exact Nat.card_pos.ne' hcardQ
  have hfact := factorization_eq_of_mul_not_dvd (Fact.out : p.Prime) hcardQ hm0 hndvd
  let S : Finset (Subgroup Q) :=
    (ncard_quotientCentSet_eq_sub_one hG).1.toFinset.filter fun H : Subgroup Q ↦ Nat.card ↥H = p ^ k
  have hS_sylow : ∀ H ∈ S, ∃ P : Sylow p Q, (P : Subgroup Q) = H := fun H hH ↦
    ⟨Sylow.ofCard H (by rw [(Finset.mem_filter.mp hH).2, hfact]), rfl⟩
  obtain ⟨H₀, hH₀S⟩ := hne
  obtain ⟨P₀, hP₀⟩ := hS_sylow H₀ hH₀S
  have hall : ∀ P : Sylow p Q, (P : Subgroup Q) ∈ S := fun P ↦ by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Q P₀ P
    have hcoe : ((g • P₀ : Sylow p Q) : Subgroup Q) = MulAut.conj g • H₀ := by
      rw [Sylow.coe_subgroup_smul, hP₀]
    rw [hcoe]
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
      (conj_smul_mem_quotientCentSet g ((Set.Finite.mem_toFinset _).mp
        (Finset.mem_filter.mp hH₀S).1)), ?_⟩
    rw [← hcoe, sylow_card_of_mul_not_dvd (g • P₀) hcardQ hndvd]
  let f : Sylow p Q → S := fun P ↦ ⟨(P : Subgroup Q), hall P⟩
  have hfbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ Sylow.ext (congrArg Subtype.val h),
     fun ⟨H, hH⟩ ↦ let ⟨P, hP⟩ := hS_sylow H hH; ⟨P, Subtype.ext hP⟩⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.ofBijective f hfbij)]

/-- **Coprime-commutation obstruction**: in a finite CA-group `G`, elements `x ∈ H₁` and
`1 ≠ y ∈ H₂` in distinct members `H₁, H₂ ∈ Group.quotientCentSet G` with coprime orders cannot
commute if `orderOf x * orderOf y` divides no `Nat.card H` for `H ∈ Group.quotientCentSet G` with
`H ≠ H₁`. -/
theorem not_coprime_commute_of_mem_quotientCentSet {G : Type*} [Group G] [Finite G]
    (hCA : IsCAGroup G) {H₁ H₂ : Subgroup (G ⧸ Subgroup.center G)}
    (hH₁ : H₁ ∈ quotientCentSet G) (hH₂ : H₂ ∈ quotientCentSet G) (hne : H₁ ≠ H₂)
    {x y : G ⧸ Subgroup.center G} (hx : x ∈ H₁) (hy : y ∈ H₂) (hy1 : y ≠ 1)
    (hcomm : Commute x y) (hcop : Nat.Coprime (orderOf x) (orderOf y))
    (hndvd : ∀ H ∈ quotientCentSet G, H ≠ H₁ → ¬ (orderOf x * orderOf y) ∣ Nat.card ↥H) :
    False := by
  have hord : orderOf (x * y) = orderOf x * orderOf y :=
    hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop
  have hxy1 : x * y ≠ 1 := fun h1 ↦ by
    have hoy : 1 < orderOf y := lt_of_le_of_ne (orderOf_pos y)
      (fun h ↦ hy1 (orderOf_eq_one_iff.mp h.symm))
    have hox : 0 < orderOf x := orderOf_pos x
    rw [h1, orderOf_one] at hord; nlinarith
  obtain ⟨H, hHA, hxyH⟩ := exists_mem_quotientCentSet_of_ne_one hxy1
  have hdvd : orderOf x * orderOf y ∣ Nat.card ↥H := by
    rw [← hord, Subgroup.orderOf_coe (⟨x * y, hxyH⟩ : H)]
    exact orderOf_dvd_natCard (⟨x * y, hxyH⟩ : H)
  have hHH₁ : H = H₁ := by_contra fun hne' ↦ hndvd H hHA hne' hdvd
  rw [hHH₁] at hxyH
  have hyH₁ : y ∈ H₁ := by simpa using H₁.mul_mem (H₁.inv_mem hx) hxyH
  exact hy1 (Subgroup.mem_bot.mp (pairwise_inf_eq_bot_quotientCentSet hCA hH₁ hH₂ hne ▸ ⟨hyH₁, hy⟩))

/-- **Normal-Sylow divisibility obstruction**: in a finite CA-group `G`, if a normal Sylow
`p`-subgroup `P₀` of `G ⧸ Z(G)` belongs to `Group.quotientCentSet G`, then no other member
`H ∈ Group.quotientCentSet G` has cardinality divisible by `p`. -/
theorem not_prime_dvd_of_normal_sylow_mem_quotientCentSet {G : Type*} [Group G] [Finite G]
    (hCA : IsCAGroup G) {p k m : ℕ} [Fact p.Prime]
    (hcardQ : Nat.card (G ⧸ Subgroup.center G) = p ^ k * m) (hndvd : ¬ p ∣ m)
    {P₀ : Subgroup (G ⧸ Subgroup.center G)} (hP₀A : P₀ ∈ quotientCentSet G)
    (hP₀card : Nat.card ↥P₀ = p ^ k) [hP₀norm : P₀.Normal]
    {H : Subgroup (G ⧸ Subgroup.center G)} (hHA : H ∈ quotientCentSet G) (hne : H ≠ P₀)
    (hdvd : p ∣ Nat.card ↥H) : False := by
  let Q := G ⧸ Subgroup.center G
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcardQ; exact Nat.card_pos.ne' hcardQ
  have hfact := factorization_eq_of_mul_not_dvd hp hcardQ hm0 hndvd
  let S₀ : Sylow p Q := Sylow.ofCard P₀ (by rw [hP₀card, hfact])
  have : S₀.Normal := hP₀norm
  obtain ⟨⟨x, hxH⟩, hxord⟩ := exists_prime_orderOf_dvd_card' (G := H) p hdvd
  have hox : orderOf x = p := (Subgroup.orderOf_coe (⟨x, hxH⟩ : H)).trans hxord
  have hxp : IsPGroup p (Subgroup.zpowers x) := IsPGroup.of_card <| by
    rw [Nat.card_zpowers, hox, pow_one]
  obtain ⟨S, hleS⟩ := hxp.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Q S₀ S
  have hSeq : ((g • S₀ : Sylow p Q) : Subgroup Q) = P₀ :=
    congrArg (fun T : Sylow p Q ↦ (T : Subgroup Q)) (Sylow.smul_eq_of_normal (g := g) (P := S₀))
  have hxP₀ : x ∈ P₀ := hSeq ▸ hleS (Subgroup.mem_zpowers x)
  have hx1 : x = 1 :=
    Subgroup.mem_bot.mp (pairwise_inf_eq_bot_quotientCentSet hCA hHA hP₀A hne ▸ ⟨hxH, hxP₀⟩)
  exact hp.ne_one (hox.symm.trans (hx1 ▸ orderOf_one))

/-- **Congruence-partition criterion**: if `G` is a finite CA-group with `HasCentralizerCount G n`
(`4 ≤ n`), `|G ⧸ Z(G)| = d * d`, and every `H ∈ Group.quotientCentSet G` has cardinality `d`, then
`G ⧸ Z(G)` is elementary abelian of prime exponent `p`. -/
theorem isMulCommutative_and_exists_prime_pow_eq_one_of_quotientCentSet_card_eq_sqrt
    {G : Type*} [Group G] [Finite G] {n d : ℕ} (hCA : IsCAGroup G)
    (hG : HasCentralizerCount G n) (hn : 4 ≤ n) (hcardQ : Nat.card (G ⧸ Subgroup.center G) = d * d)
    (hall : ∀ H ∈ quotientCentSet G, Nat.card ↥H = d) :
    IsMulCommutative (G ⧸ Subgroup.center G) ∧
      ∃ p : ℕ, p.Prime ∧ ∀ g : G ⧸ Subgroup.center G, g ^ p = 1 := by
  classical
  let Q := G ⧸ Subgroup.center G
  let A := (ncard_quotientCentSet_eq_sub_one hG).1.toFinset
  have hA_card : A.card = n - 1 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact (ncard_quotientCentSet_eq_sub_one hG).2
  let T : ↥A → Subgroup Q := fun H ↦ H.val
  have hCP : Subgroup.IsCongruencePartition T := by
    refine ⟨?_, fun H hbot ↦ ?_, fun H₁ H₂ hne ↦ pairwise_inf_eq_bot_quotientCentSet hCA
      ((Set.Finite.mem_toFinset _).mp H₁.property) ((Set.Finite.mem_toFinset _).mp H₂.property)
      (fun h ↦ hne (Subtype.ext h)), fun H₁ H₂ hne ↦ ?_, Set.eq_univ_iff_forall.mpr fun g ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < A.card)
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, fun h ↦ hab (congrArg Subtype.val h),
        fun h ↦ hac (congrArg Subtype.val h), fun h ↦ hbc (congrArg Subtype.val h)⟩
    · have h2 := (card_bounds_of_mem_quotientCentSet ((Set.Finite.mem_toFinset _).mp H.property)).1
      change H.val = ⊥ at hbot; rw [hbot, Nat.card_unique] at h2; omega
    · have hdisj : H₁.val ⊓ H₂.val = ⊥ := pairwise_inf_eq_bot_quotientCentSet hCA
        ((Set.Finite.mem_toFinset _).mp H₁.property) ((Set.Finite.mem_toFinset _).mp H₂.property)
        (fun h ↦ hne (Subtype.ext h))
      let f : ↥H₁.val × ↥H₂.val → Q := fun p ↦ (p.1 : Q) * (p.2 : Q)
      have hinj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
        change (a₁ : Q) * (b₁ : Q) = (a₂ : Q) * (b₂ : Q) at h
        have hrel : (a₂ : Q)⁻¹ * (a₁ : Q) = (b₂ : Q) * (b₁ : Q)⁻¹ := by
          calc (a₂ : Q)⁻¹ * (a₁ : Q) = (a₂ : Q)⁻¹ * ((a₁ : Q) * (b₁ : Q)) * (b₁ : Q)⁻¹ := by group
            _ = (a₂ : Q)⁻¹ * ((a₂ : Q) * (b₂ : Q)) * (b₁ : Q)⁻¹ := by rw [h]
            _ = (b₂ : Q) * (b₁ : Q)⁻¹ := by group
        have hmem : (a₂ : Q)⁻¹ * (a₁ : Q) ∈ (⊥ : Subgroup Q) := hdisj ▸
          ⟨H₁.val.mul_mem (H₁.val.inv_mem a₂.property) a₁.property,
           hrel.symm ▸ H₂.val.mul_mem b₂.property (H₂.val.inv_mem b₁.property)⟩
        have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hmem)).symm
        subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
      have hbij := bijective_of_injective_of_natCard_eq hinj
        (by rw [Nat.card_prod, hall H₁.val ((Set.Finite.mem_toFinset _).mp H₁.property),
            hall H₂.val ((Set.Finite.mem_toFinset _).mp H₂.property), hcardQ])
      refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
      obtain ⟨⟨a, b⟩, rfl⟩ := hbij.2 g
      exact Set.mem_mul.mpr ⟨a.val, a.property, b.val, b.property, rfl⟩
    · by_cases hg1 : g = 1
      · obtain ⟨H, hH⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact Set.mem_iUnion.mpr ⟨⟨H, hH⟩, hg1 ▸ one_mem _⟩
      · obtain ⟨H, hH, hgH⟩ := exists_mem_quotientCentSet_of_ne_one hg1
        exact Set.mem_iUnion.mpr ⟨⟨H, (Set.Finite.mem_toFinset _).mpr hH⟩, hgH⟩
  refine ⟨hCP.isMulCommutative, ?_⟩
  rcases hCP.surjective_pow_or_exists_prime_pow_eq_one with hsurj | ⟨p, hp, hpow, _⟩
  · exfalso
    have : Nontrivial Q := hCP.nontrivial
    obtain ⟨g, hg1⟩ := exists_ne (1 : Q)
    obtain ⟨x, hx⟩ := (hsurj (Nat.card Q) Nat.card_pos.ne').1 g
    exact hg1 (hx.symm.trans (pow_card_eq_one' (x := x)))
  · exact ⟨p, hp, hpow⟩

private lemma nonempty_mulEquiv_fin_zmod_of_module {Q : Type*} [CommGroup Q] [Finite Q]
    {p d : ℕ} [Fact p.Prime] [Module (ZMod p) (Additive Q)] (hcard : Nat.card Q = p ^ d) :
    Nonempty (Q ≃* Multiplicative (Fin d → ZMod p)) := by
  have hp : p.Prime := Fact.out
  have : Finite (Additive Q) := ‹Finite Q›
  have : Module.Finite (ZMod p) (Additive Q) := Module.Finite.of_finite
  have hfinrank : Module.finrank (ZMod p) (Additive Q) = d := by
    have h1 : p ^ Module.finrank (ZMod p) (Additive Q) = p ^ d := by
      have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive Q)
      rw [Nat.card_zmod] at hc
      exact hc.symm.trans ((Nat.card_congr Additive.toMul).trans hcard)
    exact Nat.pow_right_injective hp.one_lt h1
  let eLin : Additive Q ≃ₗ[ZMod p] (Fin d → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) (Additive Q) hfinrank).equivFun
  exact ⟨{ toFun := fun q ↦ Multiplicative.ofAdd (eLin.toEquiv (Additive.ofMul q))
           invFun := fun v ↦ Additive.toMul (eLin.toEquiv.symm (Multiplicative.toAdd v))
           left_inv := fun q ↦ by simp
           right_inv := fun v ↦ by simp
           map_mul' := fun x y ↦ by rw [ofMul_mul, LinearEquiv.coe_toEquiv, map_add, ofAdd_add] }⟩

/-- Every finite commutative group `Q` of order `p ^ d` (with `p` prime) and exponent dividing `p`
is isomorphic to the elementary abelian group `Multiplicative (Fin d → ZMod p)`. -/
theorem nonempty_mulEquiv_fin_zmod_of_pow_prime_eq_one {Q : Type*} [Group Q] [Finite Q]
    [IsMulCommutative Q] {p d : ℕ} [Fact p.Prime] (hcard : Nat.card Q = p ^ d)
    (hpow : ∀ g : Q, g ^ p = 1) : Nonempty (Q ≃* Multiplicative (Fin d → ZMod p)) :=
  let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := mul_comm' }
  let _ : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hpow, ofMul_one]
  nonempty_mulEquiv_fin_zmod_of_module hcard

end QuotientPartition

/-! ### 3. Classification of $G / Z(G)$ for $n \in \{4, 5\}$ -/

section SmallCountFourFive

private lemma nonempty_mulEquiv_zmod_prod_of_natCard_eq_prime_sq {Q : Type*} [Group Q] [Finite Q]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card Q = p ^ 2) (hnc : ¬ IsCyclic Q) :
    Nonempty (Q ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p Q := IsPGroup.of_card hcard
  have hcomm : IsMulCommutative Q := by
    have : Nontrivial Q :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; nlinarith [hp.one_lt])
    have hZ_ne : Subgroup.center Q ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot _).mp hP.center_nontrivial
    obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp
      (hcard ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center Q))
    have hk_ne0 : k ≠ 0 := fun h0 ↦
      hZ_ne (Subgroup.eq_bot_of_card_eq _ (by rw [hk_eq, h0, pow_zero]))
    by_cases hk2 : k = 2
    · have htop : Subgroup.center Q = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [hk_eq, hk2, hcard])
      exact ⟨⟨fun a b ↦ (Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top a) b).symm⟩⟩
    · have hidx : (Subgroup.center Q).index = p := by
        have hm := (Subgroup.center Q).card_mul_index
        rw [hk_eq, show k = 1 by omega, pow_one, hcard, sq] at hm
        exact Nat.mul_left_cancel hp.pos hm
      have : IsCyclic (Q ⧸ Subgroup.center Q) :=
        isCyclic_of_prime_card ((Subgroup.index_eq_card _).symm.trans hidx)
      exact isMulCommutative_of_isCyclic_quotient_center_self Q
  have hpow : ∀ g : Q, g ^ p = 1 := fun g ↦ by
    obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard g)
    have hk_ne2 : k ≠ 2 := fun h2 ↦ hnc (isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hk_eq, h2, hcard])⟩)
    exact orderOf_dvd_iff_pow_eq_one.mp
      (by rw [hk_eq]; simpa using pow_dvd_pow p (by omega : k ≤ 1))
  obtain ⟨e⟩ := nonempty_mulEquiv_fin_zmod_of_pow_prime_eq_one hcard hpow
  let e2 : Multiplicative (Fin 2 → ZMod p) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
    { toFun := fun v ↦ (Multiplicative.ofAdd (v.toAdd 0), Multiplicative.ofAdd (v.toAdd 1))
      invFun := fun ab ↦ Multiplicative.ofAdd ![ab.1.toAdd, ab.2.toAdd]
      left_inv := fun v ↦ Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
      map_mul' := fun _ _ ↦ Prod.ext rfl rfl }
  exact ⟨e.trans e2⟩

private lemma nonempty_mulEquiv_dihedralGroup_three_of_natCard_eq_six {Q : Type*} [Group Q]
    [Finite Q] (hcard : Nat.card Q = 6) (hnc : ¬ IsCyclic Q) : Nonempty (Q ≃* DihedralGroup 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow 3 Q))
  have hRcard : Nat.card ↥(R : Subgroup Q) = 3 := by
    simpa using sylow_card_of_mul_not_dvd R (k := 1) (m := 2) (by rw [hcard]; norm_num) (by decide)
  have hRidx : (R : Subgroup Q).index = 2 := by
    have hm := (R : Subgroup Q).card_mul_index; rw [hRcard, hcard] at hm; omega
  have hRnorm : (R : Subgroup Q).Normal := Subgroup.normal_of_index_eq_two hRidx
  obtain ⟨⟨a, haR⟩, ha3⟩ := exists_prime_orderOf_dvd_card' (G := (R : Subgroup Q)) 3
    (by rw [hRcard])
  have hoa : orderOf a = 3 := (Subgroup.orderOf_coe (⟨a, haR⟩ : (R : Subgroup Q))).trans ha3
  obtain ⟨b, hb2⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 (by rw [hcard]; decide)
  have hbsq : b * b = 1 := by rw [← sq, ← hb2, pow_orderOf_eq_one]
  have hb1 : b ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hb2; omega
  have ha1 : a ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hoa; omega
  have hbR : b ∉ (R : Subgroup Q) := fun h ↦ by
    have hdvd : 2 ∣ 3 := by
      have h1 : orderOf (⟨b, h⟩ : (R : Subgroup Q)) ∣ Nat.card ↥(R : Subgroup Q) :=
        orderOf_dvd_natCard _
      rw [hRcard, ← Subgroup.orderOf_coe (⟨b, h⟩ : (R : Subgroup Q)), hb2] at h1; exact h1
    omega
  have hR_eq : (R : Subgroup Q) = Subgroup.zpowers a :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr haR)
      (by rw [Nat.card_zpowers, hoa, hRcard])).symm
  have hba_conj : b * a * b⁻¹ = a⁻¹ := by
    have hmem : b * a * b⁻¹ ∈ Subgroup.zpowers a := hR_eq ▸ hRnorm.conj_mem a haR b
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hmod : a ^ k = a ^ (k % 3) := by
      rw [zpow_eq_zpow_iff_modEq, hoa]; exact (Int.mod_modEq k 3).symm
    rw [hmod] at hk
    have hk_range : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk_range with h0 | h1 | h2
    · exfalso; rw [h0, zpow_zero] at hk
      exact ha1 (by calc a = b⁻¹ * (b * a * b⁻¹) * b := by group
        _ = 1 := by rw [← hk]; group)
    · exfalso; rw [h1, zpow_one] at hk
      have hcomm : Commute a b := by
        calc a * b = (b * a * b⁻¹) * b := congrArg (· * b) hk
          _ = b * a := by group
      have hoab : orderOf (a * b) = 6 := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hoa, hb2]; decide), hoa, hb2]
      exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr
        ⟨a * b, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hoab, hcard])⟩)
    · rw [← hk, h2]
      have ha3' : a ^ (3 : ℤ) = 1 := by
        rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, ← hoa, pow_orderOf_eq_one]
      calc a ^ (2 : ℤ) = a ^ (3 : ℤ) * a⁻¹ := by group
        _ = a⁻¹ := by rw [ha3', one_mul]
  let t := b * a
  have ht_sq : t * t = 1 := by
    have hba' : b * a * b = a⁻¹ := by
      have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbsq
      rwa [hbi] at hba_conj
    calc (b * a) * (b * a) = (b * a * b) * a := by group
      _ = a⁻¹ * a := by rw [hba']
      _ = 1 := inv_mul_cancel a
  have ht1 : t ≠ 1 := fun h ↦ hbR (by
    have : b = a⁻¹ := eq_inv_of_mul_eq_one_left h
    exact this ▸ (R : Subgroup Q).inv_mem haR)
  have hbt : b * t = a := by dsimp only [t]; rw [← mul_assoc, hbsq, one_mul]
  have hgen : Subgroup.closure ({b, t} : Set Q) = ⊤ := by
    let K := Subgroup.closure ({b, t} : Set Q)
    have hd2 : 2 ∣ Nat.card ↥K := by
      rw [← hb2, Subgroup.orderOf_coe (⟨b, Subgroup.subset_closure (by simp)⟩ : K)]
      exact orderOf_dvd_natCard _
    have hd3 : 3 ∣ Nat.card ↥K := by
      rw [← hoa, ← hbt, Subgroup.orderOf_coe
        (⟨b * t, K.mul_mem (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))⟩ : K)]
      exact orderOf_dvd_natCard _
    have hdvdK : Nat.card ↥K ∣ 2 * 3 := by
      rw [show 2 * 3 = 6 by rfl, ← hcard]; exact Subgroup.card_subgroup_dvd_card K
    exact Subgroup.eq_top_of_card_eq K
      ((Nat.dvd_antisymm hdvdK
        ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hd2 hd3)).trans hcard.symm)
  exact ⟨(TauCeti.dihedralGroupMulEquiv hbsq ht_sq hb1 ht1 (hbt ▸ hoa) hgen).symm⟩

private lemma not_isCyclic_quotient_center_of_hasCentralizerCount {G : Type*} [Group G] {n : ℕ}
    (hG : HasCentralizerCount G n) (hn : 2 ≤ n) : ¬ IsCyclic (G ⧸ Subgroup.center G) := fun _ ↦ by
  have hcomm : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
  have h1 := hasCentralizerCount_one_iff_isMulCommutative.mpr hcomm
  have heq : n = 1 := hG.2.symm.trans h1.2
  omega

/-- **4-centralizer classification**: for every group `G` (finite or infinite) with
`HasCentralizerCount G 4`, `G ⧸ Subgroup.center G ≃* C₂ × C₂`. -/
theorem nonempty_quotient_center_mulEquiv_of_hasCentralizerCount_four {G : Type*} [Group G]
    (hG : HasCentralizerCount G 4) :
    Nonempty (G ⧸ Subgroup.center G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hG.1
  have hH : HasCentralizerCount H 4 := hiso.hasCentralizerCount_iff.mp hG
  obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
  have hCA : IsCAGroup H := isCAGroup_of_hasCentralizerCount_le_nine hH (by decide)
  obtain ⟨H₁, _, hq, ha2, hr2, ha_le, hr_le, _, _, _⟩ :=
    exists_max_natCard_quotientCentSet hCA hH le_rfl
  have hq4 : Nat.card (H ⧸ Subgroup.center H) = 2 ^ 2 := by
    have ha : Nat.card ↥H₁ = 2 := by omega
    have hr : Nat.card (H ⧸ Subgroup.center H) / Nat.card ↥H₁ = 2 := by omega
    rw [hq, hr, ha]; rfl
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_prod_of_natCard_eq_prime_sq Nat.prime_two hq4
    (not_isCyclic_quotient_center_of_hasCentralizerCount hH (by decide))
  exact ⟨eIso.quotCenterEquiv.trans e⟩

/-- **5-centralizer classification**: for every group `G` (finite or infinite) with
`HasCentralizerCount G 5`, `G ⧸ Subgroup.center G` is isomorphic to `DihedralGroup 3` or
`C₃ × C₃`. -/
theorem quotient_center_of_hasCentralizerCount_five {G : Type*} [Group G]
    (hG : HasCentralizerCount G 5) :
    Nonempty (G ⧸ Subgroup.center G ≃* DihedralGroup 3) ∨
      Nonempty (G ⧸ Subgroup.center G ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) := by
  classical
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hG.1
  have hH : HasCentralizerCount H 5 := hiso.hasCentralizerCount_iff.mp hG
  obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
  have hCA : IsCAGroup H := isCAGroup_of_hasCentralizerCount_le_nine hH (by decide)
  have hnc := not_isCyclic_quotient_center_of_hasCentralizerCount hH (by decide)
  obtain ⟨H₁, _, hq, ha2, hr2, ha_le, hr_le, _, _, _⟩ :=
    exists_max_natCard_quotientCentSet hCA hH (by decide)
  set q := Nat.card (H ⧸ Subgroup.center H)
  set a₁ := Nat.card ↥H₁
  set r₁ := q / a₁
  have har : (a₁ = 2 ∧ r₁ = 2) ∨ (a₁ = 2 ∧ r₁ = 3) ∨ (a₁ = 3 ∧ r₁ = 2) ∨ (a₁ = 3 ∧ r₁ = 3) := by
    omega
  rcases har with ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩
  · exfalso
    have hsum := sum_natCard_quotientCentSet_eq hCA hH (by decide)
    let A := (ncard_quotientCentSet_eq_sub_one hH).1.toFinset
    have hA4 : A.card = 4 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact (ncard_quotientCentSet_eq_sub_one hH).2
    have hge8 : 8 ≤ ∑ K ∈ A, Nat.card ↥K := by
      calc 8 = ∑ _K ∈ A, 2 := by rw [Finset.sum_const, hA4]; decide
        _ ≤ ∑ K ∈ A, Nat.card ↥K := Finset.sum_le_sum fun K hK ↦
            (card_bounds_of_mem_quotientCentSet ((Set.Finite.mem_toFinset _).mp hK)).1
    have hq4 : q = 4 := by rw [hq, ha, hr]
    change q + 3 = ∑ K ∈ A, Nat.card ↥K at hsum
    omega
  · obtain ⟨e⟩ := nonempty_mulEquiv_dihedralGroup_three_of_natCard_eq_six
      (show q = 6 by rw [hq, ha, hr]) hnc
    exact Or.inl ⟨eIso.quotCenterEquiv.trans e⟩
  · obtain ⟨e⟩ := nonempty_mulEquiv_dihedralGroup_three_of_natCard_eq_six
      (show q = 6 by rw [hq, ha, hr]) hnc
    exact Or.inl ⟨eIso.quotCenterEquiv.trans e⟩
  · obtain ⟨e⟩ := nonempty_mulEquiv_zmod_prod_of_natCard_eq_prime_sq Nat.prime_three
      (show q = 3 ^ 2 by rw [hq, ha, hr]; rfl) hnc
    exact Or.inr ⟨eIso.quotCenterEquiv.trans e⟩

end SmallCountFourFive

end Group
