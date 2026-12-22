module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.PollardDenseConvolution
import PaperLib.Combinatorics.Additive.Vosper
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.Convolution
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isoperimetric Atoms and Pollard Difference-Set Bounds in `ZMod p`

This module combines Hamidoune's isoperimetric method with Pollard's theorem on popular sumsets to
bound the difference set `U - U` of subsets of prime-order cyclic groups `ZMod p` with small
sumsets `U + V`.

## Main results

- `PaperLib.ZMod.exists_isoperimetric_atom`: given `B ⊆ ZMod p` nonempty and an admissible set `A`
  satisfying `m ≤ #A`, `#(A + B) ≤ p - m`, and `#(A + B) ≤ #A + #B + R`, produces a sign `σ : Bool`
  and an isoperimetric atom `H ⊆ ZMod p` for `B' = if σ then B else -B` satisfying `m ≤ #H`,
  `#(H + B') ≤ p - m`, `#H + #(H + B') ≤ p`, `#(H + B') ≤ #H + #B' + R`, and
  `#(H ∩ (x +ᵥ H)) ≤ m + R` for all `x ≠ 0`.
- `PaperLib.ZMod.card_mul_pred_le_of_inter_vadd_le`: double-counting inequality
  `#H * (#H - 1) ≤ M * (#(H - H) - 1)` for any finite subset `H` of an additive abelian group whose
  nontrivial translates intersect `H` in at most `M` elements.
- `PaperLib.ZMod.card_sq_add_card_sub_self_mul_le`: Cauchy--Davenport convolution bound
  `#U ^ 2 + #(U - U) * (#V - 1) ≤ #(U + V) ^ 2` when `#(U + V) < p`.
- `PaperLib.ZMod.card_sub_self_sq_sub_le_of_card_add_le`: Pollard quadratic difference-set bound
  `(#(U - U) - 2 * #U) ^ 2 ≤ 4 * (R + 1) * #(U - U) + 4` when `#(U + V) ≤ #U + #V + R`,
  `2 * #(U + V) + #(U - U) ≤ 2 * p`, and `#(U - U) ≤ 2 * #(U + V)`.
- `PaperLib.ZMod.card_sub_self_le_of_card_add_le`: explicit upper bound
  `#(U - U) ≤ 2 * #U + 4 * √((R + 1) * #U) + 8 * (R + 1) + 4` deduced from the quadratic bound.
- `PaperLib.ZMod.card_sub_self_le_two_mul_card_add`: auxiliary regime check
  `#(U - U) ≤ 2 * #(U + V)` when `#U ≤ #V`, `4 * R ≤ #V`, and `20 ≤ #V`.

## References

- J. M. Pollard, *A generalisation of the theorem of Cauchy and Davenport*, J. London Math. Soc.
  (2) 8 (1974), 460--462.
- Y. O. Hamidoune, *An isoperimetric method in additive theory*, J. Algebra 179 (1996), 622--630.
- Y. O. Hamidoune, *Some additive applications of the isoperimetric approach*, Ann. Inst. Fourier
  (Grenoble) 58 (2008), 2007--2036.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006.
* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset Pointwise

namespace PaperLib.ZMod

/-! ### Private auxiliary identities -/

private lemma card_inter_vadd_eq_card_sub_fiber {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : G) :
    #(A ∩ (t +ᵥ A)) = #{ab ∈ A ×ˢ A | ab.1 - ab.2 = t} := by
  refine Finset.card_nbij' (fun a ↦ (a, a - t)) (fun ab ↦ ab.1) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_vadd_finset, vadd_eq_add,
      Finset.mem_filter, Finset.mem_product] at ha ⊢
    rcases ha with ⟨haA, b, hbA, hba⟩
    have hsub : a - t = b := by rw [← hba]; abel
    exact ⟨⟨haA, hsub ▸ hbA⟩, by abel⟩
  · intro ab hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
      Finset.mem_vadd_finset, vadd_eq_add] at hab ⊢
    rcases hab with ⟨⟨ha, hb⟩, hsub⟩
    exact ⟨ha, ab.2, hb, by rw [← hsub]; abel⟩
  · intro a _; rfl
  · intro ab hab
    simp only [Finset.mem_coe, Finset.mem_filter] at hab
    ext
    · rfl
    · dsimp; rw [← hab.2]; abel

private lemma sum_card_inter_vadd_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) :
    ∑ t ∈ A - A, #(A ∩ (t +ᵥ A)) = #A ^ 2 := by
  have h1 : ∑ t ∈ A - A, #(A ∩ (t +ᵥ A)) =
      ∑ t ∈ A - A, #{ab ∈ A ×ˢ A | ab.1 - ab.2 = t} :=
    Finset.sum_congr rfl fun t _ ↦ card_inter_vadd_eq_card_sub_fiber A t
  rw [h1, Finset.sum_card_fiberwise_eq_card_filter]
  have hfilt : {ab ∈ A ×ˢ A | ab.1 - ab.2 ∈ A - A} = A ×ˢ A := by
    rw [Finset.filter_eq_self]
    intro ab hab
    rw [Finset.mem_product] at hab
    exact Finset.sub_mem_sub hab.1 hab.2
  rw [hfilt, Finset.card_product, sq]

private lemma card_inter_vadd_eq_addConvolution_neg {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : G) :
    #(A ∩ (t +ᵥ A)) = A.addConvolution (-A) t := by
  rw [card_inter_vadd_eq_card_sub_fiber, ← Finset.card_add_eq]
  refine Finset.card_nbij' (fun ab ↦ (ab.1, -ab.2)) (fun ab ↦ (ab.1, -ab.2)) ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_neg] at hab ⊢
    exact ⟨⟨hab.1.1, ⟨ab.2, hab.1.2, rfl⟩⟩, by rw [← sub_eq_add_neg]; exact hab.2⟩
  · intro ab hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_neg] at hab ⊢
    rcases hab with ⟨⟨ha, b, hb, hbe⟩, hsum⟩
    have hneg : -ab.2 = b := by rw [← hbe, neg_neg]
    exact ⟨⟨ha, hneg ▸ hb⟩, by rw [sub_neg_eq_add]; exact hsum⟩
  · intro ab _; ext <;> simp
  · intro ab _; ext <;> simp

private lemma card_le_card_add_of_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {B : Finset G} (hB : B.Nonempty) :
    #A ≤ #(A + B) := by
  rcases hB with ⟨b, hb⟩
  calc #A = #(b +ᵥ A) := (Finset.card_vadd_finset b A).symm
    _ ≤ #(A + B) := by
      refine Finset.card_le_card fun x hx ↦ ?_
      rw [Finset.mem_vadd_finset] at hx
      rcases hx with ⟨a, ha, rfl⟩
      rw [vadd_eq_add, add_comm b a]
      exact Finset.add_mem_add ha hb

private lemma card_sq_add_card_sub_self_mul_le_sum_conv {p : ℕ} [Fact p.Prime]
    {U V : Finset (ZMod p)} (hV : V.Nonempty) (hT_lt : #(U + V) < p) :
    #U ^ 2 + #(U - U) * (#V - 1) ≤
      ∑ t ∈ U - U, (U + V).addConvolution (-(U + V)) t := by
  have hterm : ∀ t ∈ U - U,
      #(U ∩ (t +ᵥ U)) + (#V - 1) ≤ (U + V).addConvolution (-(U + V)) t := by
    intro t ht
    rw [Finset.mem_sub] at ht
    rcases ht with ⟨a, ha, b, hb, rfl⟩
    set Ut := U ∩ ((a - b) +ᵥ U)
    have hUt_ne : Ut.Nonempty := by
      refine ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_vadd_finset.mpr ⟨b, hb, ?_⟩⟩⟩
      simp [vadd_eq_add]
    have hsub : Ut + V ⊆ (U + V) ∩ ((a - b) +ᵥ (U + V)) := by
      intro z hz
      rw [Finset.mem_add] at hz
      rcases hz with ⟨u, hu, v, hv, rfl⟩
      rw [Finset.mem_inter] at hu
      refine Finset.mem_inter.mpr ⟨Finset.add_mem_add hu.1 hv, ?_⟩
      rw [Finset.mem_vadd_finset] at hu
      rcases hu.2 with ⟨u', hu', rfl⟩
      refine Finset.mem_vadd_finset.mpr ⟨u' + v, Finset.add_mem_add hu' hv, ?_⟩
      simp only [vadd_eq_add]
      abel
    have hUtV_lt : #(Ut + V) < p :=
      lt_of_le_of_lt (Finset.card_le_card (hsub.trans Finset.inter_subset_left)) hT_lt
    have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hUt_ne hV
    have hcd' : #Ut + #V - 1 ≤ #(Ut + V) := by omega
    have hcard : #(Ut + V) ≤ (U + V).addConvolution (-(U + V)) (a - b) := by
      rw [← card_inter_vadd_eq_addConvolution_neg]
      exact Finset.card_le_card hsub
    have hV1 : 1 ≤ #V := Finset.Nonempty.card_pos hV
    omega
  calc #U ^ 2 + #(U - U) * (#V - 1)
      = (∑ t ∈ U - U, #(U ∩ (t +ᵥ U))) + ∑ _t ∈ U - U, (#V - 1) := by
        rw [sum_card_inter_vadd_sub, Finset.sum_const, smul_eq_mul]
    _ = ∑ t ∈ U - U, (#(U ∩ (t +ᵥ U)) + (#V - 1)) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ t ∈ U - U, (U + V).addConvolution (-(U + V)) t :=
        Finset.sum_le_sum hterm

/-! ### Section 1: Isoperimetric atoms in `ZMod p` -/

/-- Existence of a Hamidoune isoperimetric atom in `ZMod p`: given a nonempty `B ⊆ ZMod p` and an
admissible set `A` with `m ≤ #A`, `#(A + B) ≤ p - m`, and `#(A + B) ≤ #A + #B + R`, there exist a
sign `σ : Bool` and an atom `H ⊆ ZMod p` for `B' = if σ then B else -B` satisfying `m ≤ #H`,
`#(H + B') ≤ p - m`, `#H + #(H + B') ≤ p`, `#(H + B') ≤ #H + #B' + R`, and the translate-overlap
bound `#(H ∩ (x +ᵥ H)) ≤ m + R` for every nonzero `x : ZMod p`. -/
theorem exists_isoperimetric_atom {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
    {m R : ℕ} (hm : 1 ≤ m) (hB : B.Nonempty)
    (hex : ∃ A : Finset (ZMod p), m ≤ #A ∧ #(A + B) ≤ p - m ∧ #(A + B) ≤ #A + #B + R) :
    ∃ (σ : Bool) (H : Finset (ZMod p)),
      let B' : Finset (ZMod p) := if σ then B else -B
      m ≤ #H ∧ #(H + B') ≤ p - m ∧ #H + #(H + B') ≤ p ∧
      #(H + B') ≤ #H + #B' + R ∧
      ∀ x : ZMod p, x ≠ 0 → #(H ∩ (x +ᵥ H)) ≤ m + R := by
  have hp : p.Prime := Fact.out
  let Bfn : Bool → Finset (ZMod p) := fun σ ↦ if σ then B else -B
  have hBfn_card : ∀ σ, #(Bfn σ) = #B := by
    intro σ; cases σ <;> simp [Bfn]
  have hBfn_ne : ∀ σ, (Bfn σ).Nonempty := by
    intro σ; cases σ
    · simpa [Bfn] using hB
    · simpa [Bfn] using hB
  have hBfn_not : ∀ σ, Bfn (!σ) = -Bfn σ := by
    intro σ; cases σ <;> simp [Bfn]
  let U : Finset (Bool × Finset (ZMod p)) :=
    (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (ZMod p)).powerset
  let F : Finset (Bool × Finset (ZMod p)) :=
    U.filter fun pY ↦ m ≤ #pY.2 ∧ #(pY.2 + Bfn pY.1) ≤ p - m
  have hmemF : ∀ σ (Y : Finset (ZMod p)),
      (σ, Y) ∈ F ↔ m ≤ #Y ∧ #(Y + Bfn σ) ≤ p - m := by
    intro σ Y
    simp [F, U]
  rcases hex with ⟨A, hAm, hABm, hABR⟩
  have hA_mem : (true, A) ∈ F := (hmemF true A).mpr ⟨hAm, hABm⟩
  let κ : Bool × Finset (ZMod p) → ℕ := fun pY ↦ #(pY.2 + Bfn pY.1) - #pY.2
  let obj : Bool × Finset (ZMod p) → ℕ := fun pY ↦ κ pY * (p + 1) + #pY.2
  rcases Finset.exists_min_image F obj ⟨(true, A), hA_mem⟩ with ⟨⟨σ, H⟩, hH_mem, hH_min⟩
  have hmin_κ : ∀ pY ∈ F, κ (σ, H) ≤ κ pY := by
    intro pY hpY
    have hle := hH_min pY hpY
    have hY_le : #pY.2 ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ pY.2
    have hH_le : #H ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ H
    dsimp [obj] at hle
    nlinarith
  have hmin_card : ∀ pY ∈ F, κ pY ≤ κ (σ, H) → #H ≤ #pY.2 := by
    intro pY hpY hκ
    have hle := hH_min pY hpY
    have hκeq : κ pY = κ (σ, H) := le_antisymm hκ (hmin_κ pY hpY)
    dsimp [obj] at hle
    rw [hκeq] at hle
    omega
  rcases (hmemF σ H).mp hH_mem with ⟨hHm, hHBm⟩
  set B₀ : Finset (ZMod p) := Bfn σ
  have hH_le_HB : #H ≤ #(H + B₀) := card_le_card_add_of_nonempty H (hBfn_ne σ)
  have hA_le_AB : #A ≤ #(A + B) := card_le_card_add_of_nonempty A hB
  have hH_R : #(H + B₀) ≤ #H + #B₀ + R := by
    have hκA : κ (σ, H) ≤ κ (true, A) := hmin_κ (true, A) hA_mem
    have hB0_eq : #B₀ = #B := hBfn_card σ
    dsimp [κ, Bfn] at hκA
    change #(H + B₀) - #H ≤ #(A + B) - #A at hκA
    omega
  have hH_dual : #H + #(H + B₀) ≤ p := by
    set Hstar : Finset (ZMod p) := Finset.univ \ (H + B₀)
    have hHstar_card : #Hstar = p - #(H + B₀) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
    have hHstar_m : m ≤ #Hstar := by omega
    have hHstar_sub : Hstar + (-B₀) ⊆ Finset.univ \ H := by
      intro z hz
      rw [Finset.mem_add] at hz
      rcases hz with ⟨w, hw, y, hy, rfl⟩
      rw [Finset.mem_neg] at hy
      rcases hy with ⟨b, hb, rfl⟩
      rw [Finset.mem_sdiff] at hw ⊢
      refine ⟨Finset.mem_univ _, fun hmem ↦ hw.2 ?_⟩
      have heq : w = (w + -b) + b := by abel
      rw [heq]
      exact Finset.add_mem_add hmem hb
    have hHstar_add_le : #(Hstar + (-B₀)) ≤ p - #H := by
      calc #(Hstar + (-B₀)) ≤ #(Finset.univ \ H) := Finset.card_le_card hHstar_sub
        _ = p - #H := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
    have hHstar_mem : (!σ, Hstar) ∈ F := by
      rw [hmemF, hBfn_not]
      exact ⟨hHstar_m, le_trans hHstar_add_le (Nat.sub_le_sub_left hHm p)⟩
    have hκ_star : κ (!σ, Hstar) ≤ κ (σ, H) := by
      dsimp [κ]
      rw [hBfn_not]
      change #(Hstar + -B₀) - #Hstar ≤ #(H + B₀) - #H
      have hHB_le_p : #(H + B₀) ≤ p := by
        simpa [ZMod.card] using Finset.card_le_univ (H + B₀)
      omega
    have hle_star : #H ≤ #Hstar := hmin_card (!σ, Hstar) hHstar_mem hκ_star
    have hHB_le_p : #(H + B₀) ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ (H + B₀)
    omega
  refine ⟨σ, H, hHm, hHBm, hH_dual, hH_R, ?_⟩
  intro x hx
  by_contra hgt
  push Not at hgt
  set H₁ : Finset (ZMod p) := H ∩ (x +ᵥ H)
  set H₂ : Finset (ZMod p) := H ∪ (x +ᵥ H)
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hH_lt_p : #H < p := by omega
  have hxH_ne : x +ᵥ H ≠ H := ZMod.vadd_ne_self_of_nonempty_of_card_lt hp hH_ne hH_lt_p hx
  have hH1_lt : #H₁ < #H := by
    refine Finset.card_lt_card ⟨Finset.inter_subset_left, ?_⟩
    intro hsub
    have hH_sub_xH : H ⊆ x +ᵥ H := hsub.trans Finset.inter_subset_right
    have heq : H = x +ᵥ H :=
      Finset.eq_of_subset_of_card_le hH_sub_xH (by rw [Finset.card_vadd_finset])
    exact hxH_ne heq.symm
  have hH1_m : m ≤ #H₁ := by omega
  have hH1_ne : H₁.Nonempty := Finset.card_pos.mp (by omega)
  have hH1_add_sub : H₁ + B₀ ⊆ (H + B₀) ∩ (x +ᵥ (H + B₀)) := by
    intro z hz
    rw [Finset.mem_add] at hz
    rcases hz with ⟨h, hh, b, hb, rfl⟩
    rw [Finset.mem_inter] at hh
    refine Finset.mem_inter.mpr ⟨Finset.add_mem_add hh.1 hb, ?_⟩
    rw [Finset.mem_vadd_finset] at hh
    rcases hh.2 with ⟨h', hh', rfl⟩
    refine Finset.mem_vadd_finset.mpr ⟨h' + b, Finset.add_mem_add hh' hb, ?_⟩
    simp only [vadd_eq_add]
    abel
  have hH2_add_eq : H₂ + B₀ = (H + B₀) ∪ (x +ᵥ (H + B₀)) := by
    ext z
    simp only [H₂, Finset.mem_union, Finset.mem_add, Finset.mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨a, ha | ⟨a', ha', rfl⟩, b, hb, rfl⟩
      · exact Or.inl ⟨a, ha, b, hb, rfl⟩
      · exact Or.inr ⟨a' + b, ⟨a', ha', b, hb, rfl⟩, by abel⟩
    · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨w, ⟨a', ha', b, hb, rfl⟩, rfl⟩)
      · exact ⟨a, Or.inl ha, b, hb, rfl⟩
      · exact ⟨x + a', Or.inr ⟨a', ha', rfl⟩, b, hb, by abel⟩
  have hH1_add_le : #(H₁ + B₀) ≤ p - m :=
    le_trans (Finset.card_le_card (hH1_add_sub.trans Finset.inter_subset_left)) hHBm
  have hH1_mem : (σ, H₁) ∈ F := (hmemF σ H₁).mpr ⟨hH1_m, hH1_add_le⟩
  have hB0_ne : B₀.Nonempty := hBfn_ne σ
  have hcd := ZMod.cauchy_davenport hp hH1_ne hB0_ne
  have hH1_add_lt : #(H₁ + B₀) < p := by omega
  have hB0_pos : 1 ≤ #B₀ := Finset.Nonempty.card_pos hB0_ne
  have hinter_lb : #H₁ + #B₀ - 1 ≤ #((H + B₀) ∩ (x +ᵥ (H + B₀))) := by
    have h1 : #H₁ + #B₀ - 1 ≤ #(H₁ + B₀) := by omega
    exact le_trans h1 (Finset.card_le_card hH1_add_sub)
  have hunion_inter_HB :
      #(H₂ + B₀) + #((H + B₀) ∩ (x +ᵥ (H + B₀))) = 2 * #(H + B₀) := by
    rw [hH2_add_eq, Finset.card_union_add_card_inter, Finset.card_vadd_finset, two_mul]
  have hH2_add_le : #(H₂ + B₀) ≤ p - m := by omega
  have hH2_m : m ≤ #H₂ := le_trans hHm (Finset.card_le_card Finset.subset_union_left)
  have hH2_mem : (σ, H₂) ∈ F := (hmemF σ H₂).mpr ⟨hH2_m, hH2_add_le⟩
  have hH1_le_add : #H₁ ≤ #(H₁ + B₀) := card_le_card_add_of_nonempty H₁ hB0_ne
  have hH2_le_add : #H₂ ≤ #(H₂ + B₀) := card_le_card_add_of_nonempty H₂ hB0_ne
  have hcard_H12 : #H₂ + #H₁ = 2 * #H := by
    rw [Finset.card_union_add_card_inter, Finset.card_vadd_finset, two_mul]
  have hsubmod : #(H₁ + B₀) + #(H₂ + B₀) ≤ 2 * #(H + B₀) := by
    have hle := Finset.card_le_card hH1_add_sub
    omega
  have hκ1 : κ (σ, H) ≤ κ (σ, H₁) := hmin_κ (σ, H₁) hH1_mem
  have hκ2 : κ (σ, H) ≤ κ (σ, H₂) := hmin_κ (σ, H₂) hH2_mem
  have hκ1_le : κ (σ, H₁) ≤ κ (σ, H) := by
    change #(H + B₀) - #H ≤ #(H₁ + B₀) - #H₁ at hκ1
    change #(H + B₀) - #H ≤ #(H₂ + B₀) - #H₂ at hκ2
    change #(H₁ + B₀) - #H₁ ≤ #(H + B₀) - #H
    omega
  have hH_le_H1 : #H ≤ #H₁ := hmin_card (σ, H₁) hH1_mem hκ1_le
  omega

/-! ### Section 2: Difference-set bounds via translate overlaps and Pollard's theorem -/

/-- Double-counting bound relating `#H` and `#(H - H)` for a nonempty finite subset `H` from a
uniform bound on nontrivial translate intersections `#(H ∩ (x +ᵥ H)) ≤ M` in any additive
commutative group. -/
theorem card_mul_pred_le_of_inter_vadd_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : Finset G} (hH : H.Nonempty) {M : ℕ} (hinter : ∀ x : G, x ≠ 0 → #(H ∩ (x +ᵥ H)) ≤ M) :
    #H * (#H - 1) ≤ M * (#(H - H) - 1) := by
  rcases hH with ⟨h₀, hh₀⟩
  have h0_mem : (0 : G) ∈ H - H := by
    simpa using Finset.sub_mem_sub hh₀ hh₀
  have hsum : ∑ t ∈ H - H, #(H ∩ (t +ᵥ H)) = #H ^ 2 := sum_card_inter_vadd_sub H
  have hsplit : ∑ t ∈ H - H, #(H ∩ (t +ᵥ H)) =
      #(H ∩ ((0 : G) +ᵥ H)) + ∑ t ∈ (H - H).erase 0, #(H ∩ (t +ᵥ H)) :=
    (Finset.add_sum_erase (H - H) (fun t ↦ #(H ∩ (t +ᵥ H))) h0_mem).symm
  have h0_card : #(H ∩ ((0 : G) +ᵥ H)) = #H := by simp
  have herase_le : ∑ t ∈ (H - H).erase 0, #(H ∩ (t +ᵥ H)) ≤ M * (#(H - H) - 1) := by
    calc ∑ t ∈ (H - H).erase 0, #(H ∩ (t +ᵥ H))
        ≤ ∑ _t ∈ (H - H).erase 0, M :=
          Finset.sum_le_sum fun t ht ↦ hinter t (Finset.ne_of_mem_erase ht)
      _ = #((H - H).erase 0) * M := by rw [Finset.sum_const, smul_eq_mul]
      _ = M * (#(H - H) - 1) := by rw [Finset.card_erase_of_mem h0_mem, mul_comm]
  have hH_pos : 1 ≤ #H := Finset.card_pos.mpr ⟨h₀, hh₀⟩
  have hsq : #H ^ 2 = #H + #H * (#H - 1) := by
    have : #H = (#H - 1) + 1 := by omega
    calc #H ^ 2 = #H * #H := sq #H
      _ = #H * ((#H - 1) + 1) := by rw [← this]
      _ = #H + #H * (#H - 1) := by ring
  omega

/-- Cauchy--Davenport convolution bound in `ZMod p`: if `#(U + V) < p` with `V` nonempty, then
`#U ^ 2 + #(U - U) * (#V - 1) ≤ #(U + V) ^ 2`. -/
theorem card_sq_add_card_sub_self_mul_le {p : ℕ} [Fact p.Prime]
    {U V : Finset (ZMod p)} (hV : V.Nonempty)
    (hT_lt : #(U + V) < p) :
    #U ^ 2 + #(U - U) * (#V - 1) ≤ #(U + V) ^ 2 := by
  calc #U ^ 2 + #(U - U) * (#V - 1)
      ≤ ∑ t ∈ U - U, (U + V).addConvolution (-(U + V)) t :=
        card_sq_add_card_sub_self_mul_le_sum_conv hV hT_lt
    _ ≤ ∑ t : ZMod p, (U + V).addConvolution (-(U + V)) t :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = #(U + V) * #(-(U + V)) := Finset.sum_addConvolution_eq_mul (U + V) (-(U + V))
    _ = #(U + V) ^ 2 := by rw [Finset.card_neg, sq]

/-- Quadratic Pollard difference-set bound in `ZMod p`: under `#(U + V) ≤ #U + #V + R`,
`2 * #(U + V) + #(U - U) ≤ 2 * p`, and `#(U - U) ≤ 2 * #(U + V)`, the difference set satisfies
`(#(U - U) - 2 * #U) ^ 2 ≤ 4 * (R + 1) * #(U - U) + 4`. -/
theorem card_sub_self_sq_sub_le_of_card_add_le {p : ℕ} [Fact p.Prime]
    {U V : Finset (ZMod p)} (hU : U.Nonempty) (hV : V.Nonempty)
    {R : ℕ} (hadd : #(U + V) ≤ #U + #V + R)
    (hwrap : 2 * #(U + V) + #(U - U) ≤ 2 * p)
    (hD_le : #(U - U) ≤ 2 * #(U + V)) :
    ((#(U - U) : ℝ) - 2 * (#U : ℝ)) ^ 2 ≤ 4 * ((R : ℝ) + 1) * (#(U - U) : ℝ) + 4 := by
  set s := #(U + V)
  set u := #U
  set v := #V
  set d := #(U - U)
  set c : ZMod p → ℕ := fun t ↦ (U + V).addConvolution (-(U + V)) t
  have hd_pos : 1 ≤ d := by
    rcases hU with ⟨a, ha⟩
    exact Finset.card_pos.mpr ⟨0, by simpa using Finset.sub_mem_sub ha ha⟩
  have hT_lt : s < p := by omega
  set k := d / 2
  set rem := d % 2
  have hdk : 2 * k + rem = d := Nat.div_add_mod d 2
  have hrem_le : rem ≤ 1 := by omega
  set r₀ := s - k
  have hk_le_s : k ≤ s := by omega
  have hr0_le_s : r₀ ≤ s := Nat.sub_le s k
  have hr0_le_neg : r₀ ≤ #(-(U + V)) := by rw [Finset.card_neg]; exact hr0_le_s
  have hpoll := ZMod.pollard_sum_min hr0_le_s hr0_le_neg
  have hmin_eq : min p (s + #(-(U + V)) - r₀) = 2 * s - r₀ := by
    rw [Finset.card_neg]
    have hle : s + s - r₀ ≤ p := by omega
    rw [Nat.min_eq_right hle]
    omega
  rw [hmin_eq] at hpoll
  have hsum_all : ∑ t : ZMod p, c t = s ^ 2 := by
    change ∑ t : ZMod p, (U + V).addConvolution (-(U + V)) t = #(U + V) ^ 2
    rw [Finset.sum_addConvolution_eq_mul, Finset.card_neg, sq]
  have hsum_decomp :
      (∑ t : ZMod p, min r₀ (c t)) + (∑ t : ZMod p, (c t - min r₀ (c t))) = s ^ 2 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ t : ZMod p, (min r₀ (c t) + (c t - min r₀ (c t)))
        = ∑ t : ZMod p, c t :=
          Finset.sum_congr rfl fun t _ ↦ Nat.add_sub_of_le (Nat.min_le_right _ _)
      _ = s ^ 2 := hsum_all
  have hsum_U : ∑ t ∈ U - U, c t ≤ d * r₀ + ∑ t : ZMod p, (c t - min r₀ (c t)) := by
    calc ∑ t ∈ U - U, c t
        = ∑ t ∈ U - U, (min r₀ (c t) + (c t - min r₀ (c t))) :=
          Finset.sum_congr rfl fun t _ ↦ (Nat.add_sub_of_le (Nat.min_le_right _ _)).symm
      _ ≤ ∑ t ∈ U - U, (r₀ + (c t - min r₀ (c t))) :=
          Finset.sum_le_sum fun t _ ↦ Nat.add_le_add_right (Nat.min_le_left _ _) _
      _ = (∑ _t ∈ U - U, r₀) + ∑ t ∈ U - U, (c t - min r₀ (c t)) := Finset.sum_add_distrib
      _ = d * r₀ + ∑ t ∈ U - U, (c t - min r₀ (c t)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d * r₀ + ∑ t : ZMod p, (c t - min r₀ (c t)) :=
          Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) _
  have hconv_lb : u ^ 2 + d * (v - 1) ≤ ∑ t ∈ U - U, c t :=
    card_sq_add_card_sub_self_mul_le_sum_conv hV hT_lt
  have hpoll' : r₀ * (2 * s - r₀) ≤ ∑ t : ZMod p, min r₀ (c t) := hpoll
  have hnat : u ^ 2 + d * (v - 1) + r₀ * (2 * s - r₀) ≤ d * r₀ + s ^ 2 := by omega
  have hv_pos : 1 ≤ v := Finset.Nonempty.card_pos hV
  have hreal : ((u : ℝ) ^ 2) + (d : ℝ) * ((v : ℝ) - 1) +
      (r₀ : ℝ) * (2 * (s : ℝ) - (r₀ : ℝ)) ≤ (d : ℝ) * (r₀ : ℝ) + (s : ℝ) ^ 2 := by
    have hcast : ((u ^ 2 + d * (v - 1) + r₀ * (2 * s - r₀) : ℕ) : ℝ) ≤
        ((d * r₀ + s ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast [Nat.cast_sub hv_pos,
      Nat.cast_sub (le_trans hr0_le_s (Nat.le_mul_of_pos_left s two_pos))] at hcast
    linarith
  have hr0_real : (r₀ : ℝ) + (k : ℝ) = (s : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hk_le_s
  have hdk_real : 2 * (k : ℝ) + (rem : ℝ) = (d : ℝ) := by
    exact_mod_cast hdk
  have hrem_real : (rem : ℝ) ≤ 1 := by exact_mod_cast hrem_le
  have hrem_nonneg : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
  have hadd_real : (s : ℝ) ≤ (u : ℝ) + (v : ℝ) + (R : ℝ) := by exact_mod_cast hadd
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hrem_sq : (rem : ℝ) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- Explicit linear-plus-square-root difference-set bound in `ZMod p` deduced from
`card_sub_self_sq_sub_le_of_card_add_le`. -/
theorem card_sub_self_le_of_card_add_le {p : ℕ} [Fact p.Prime]
    {U V : Finset (ZMod p)} (hU : U.Nonempty) (hV : V.Nonempty)
    {R : ℕ} (hadd : #(U + V) ≤ #U + #V + R)
    (hwrap : 2 * #(U + V) + #(U - U) ≤ 2 * p)
    (hD_le : #(U - U) ≤ 2 * #(U + V)) :
    (#(U - U) : ℝ) ≤ 2 * (#U : ℝ) + 4 * Real.sqrt (((R : ℝ) + 1) * (#U : ℝ)) +
      8 * ((R : ℝ) + 1) + 4 := by
  have hq := card_sub_self_sq_sub_le_of_card_add_le hU hV hadd hwrap hD_le
  set c : ℝ := (R : ℝ) + 1
  set u : ℝ := (#U : ℝ)
  set d : ℝ := (#(U - U) : ℝ)
  have hc : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) R]
  have hu : 0 ≤ u := Nat.cast_nonneg #U
  have hcu : 0 ≤ c * u := by positivity
  have hsq : Real.sqrt (c * u) ^ 2 = c * u := Real.sq_sqrt hcu
  have hrt : 0 ≤ Real.sqrt (c * u) := Real.sqrt_nonneg (c * u)
  nlinarith

/-- Regime check ensuring `#(U - U) ≤ 2 * #(U + V)` whenever `#(U + V) ≤ #U + #V + R`,
`#(U + V) < p`, `#U ≤ #V`, `4 * R ≤ #V`, and `20 ≤ #V`. -/
theorem card_sub_self_le_two_mul_card_add {p : ℕ} [Fact p.Prime]
    {U V : Finset (ZMod p)} (hU : U.Nonempty) (hV : V.Nonempty)
    {R : ℕ} (hadd : #(U + V) ≤ #U + #V + R)
    (hT_lt : #(U + V) < p) (hUV : #U ≤ #V) (hR : 4 * R ≤ #V) (hV20 : 20 ≤ #V) :
    #(U - U) ≤ 2 * #(U + V) := by
  by_contra hgt
  push Not at hgt
  have hconv := card_sq_add_card_sub_self_mul_le hV hT_lt
  have hv_le_s : #V ≤ #(U + V) := by
    rw [add_comm]
    exact card_le_card_add_of_nonempty V hU
  have hv_pos : 1 ≤ #V := Finset.Nonempty.card_pos hV
  have hstep : #U ^ 2 + 2 * #(U + V) * (#V - 1) ≤ #(U + V) ^ 2 := by
    have hmul : 2 * #(U + V) * (#V - 1) ≤ #(U - U) * (#V - 1) :=
      Nat.mul_le_mul_right (#V - 1) (le_of_lt hgt)
    exact le_trans (Nat.add_le_add_left hmul _) hconv
  zify [hv_pos] at hstep hadd hv_le_s hUV hR hV20
  nlinarith

/-! ### Private non-vacuity checks -/

private example :
    ∃ (σ : Bool) (H : Finset (ZMod 7)),
      let B' : Finset (ZMod 7) :=
        if σ then ({0, 1} : Finset (ZMod 7)) else -({0, 1} : Finset (ZMod 7))
      2 ≤ #H ∧ #(H + B') ≤ 7 - 2 ∧ #H + #(H + B') ≤ 7 ∧
      #(H + B') ≤ #H + #B' + 0 ∧
      ∀ x : ZMod 7, x ≠ 0 → #(H ∩ (x +ᵥ H)) ≤ 2 + 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact exists_isoperimetric_atom (p := 7) (B := {0, 1}) (m := 2) (R := 0)
    (by decide) (by decide) ⟨{0, 1}, by decide +revert, by decide +revert, by decide +revert⟩

private example :
    (#(({0, 1, 2} : Finset (ZMod 11)) - ({0, 1, 2} : Finset (ZMod 11))) : ℝ) ≤
      2 * (#({0, 1, 2} : Finset (ZMod 11)) : ℝ) +
      4 * Real.sqrt (((0 : ℕ) + 1 : ℝ) * (#({0, 1, 2} : Finset (ZMod 11)) : ℝ)) +
      8 * (((0 : ℕ) : ℝ) + 1) + 4 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact card_sub_self_le_of_card_add_le (p := 11) (U := {0, 1, 2}) (V := {0, 1, 2}) (R := 0)
    (by decide +revert) (by decide +revert) (by decide +revert)
    (by decide +revert) (by decide +revert)

end PaperLib.ZMod
