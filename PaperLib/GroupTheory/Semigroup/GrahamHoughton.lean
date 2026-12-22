module

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Stability
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# FitzGerald–Hall Factorization and Graham–Houghton Graphs

Nonempty list products in semigroups, the Miller–Clifford and Green-chain product lemmas,
FitzGerald–Hall alternating idempotent factorizations of regular elements in idempotent-generated
semigroups, and the Graham–Houghton bipartite graph $\mathrm{GH}(D_{e_0})$ of an idempotent
$\mathcal{D}$-class together with Graham's connectedness theorem.

## Main declarations

- `Semigroup.listProd`, `Semigroup.listProd_append`,
  `Semigroup.mem_subsemigroupClosure_iff_exists_listProd`: nonempty semigroup list products and
  subsemigroup closure membership.
- `Semigroup.greenR_and_greenL_mul_of_greenL_greenR`,
  `Semigroup.greenR_and_greenL_listProd_of_chain`, `Semigroup.greenD_listProd_of_chain`,
  `Semigroup.greenR_and_greenL_listProd_of_alternating`,
  `Semigroup.isVonNeumannRegularElem_of_greenD_of_isIdempotentElem`,
  `Semigroup.fitzGerald_hall_factorization`: Miller–Clifford, Green-chain product laws, and the
  FitzGerald–Hall alternating idempotent factorization.
- `Semigroup.greenRDSetoid`, `Semigroup.greenLDSetoid`, `Semigroup.GHVertex`, `Semigroup.ghAdjRL`,
  `Semigroup.grahamHoughtonGraph`, `Semigroup.eq_of_greenR_greenL_of_isIdempotentElem`,
  `Semigroup.grahamHoughtonGraph_adj_iff_isSubgroupSet`,
  `Semigroup.grahamHoughtonGraph_isBipartiteWith`, `Semigroup.grahamHoughtonGraph_isBipartite`,
  `Semigroup.grahamHoughtonGraph_connected`: Graham–Houghton graph API, bipartiteness, and
  connectedness for idempotent-generated semigroups.
- `Semigroup.exists_nontrivial_grahamHoughtonGraph_connected`,
  `Semigroup.exists_nontrivial_grahamHoughtonGraph_adj_and_not_adj`: `[Nontrivial]` positive
  (`Connected`, `Adj`) and concrete negative (non-adjacent `GHVertex`) witnesses.
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Nonempty List Products -/

section ListProd
variable {S : Type*} [Semigroup S]

/-- Product of a nonempty list of elements in a semigroup, folded from left to right. -/
def listProd (L : List S) (hL : L ≠ []) : S := L.tail.foldl (· * ·) (L.head hL)

/-- Definitional unfolding of `Semigroup.listProd`. -/
lemma listProd_def (L : List S) (hL : L ≠ []) :
    listProd L hL = L.tail.foldl (· * ·) (L.head hL) := rfl

private lemma foldl_mul_eq (a b : S) (xs : List S) :
    xs.foldl (· * ·) (a * b) = a * xs.foldl (· * ·) b := by
  induction xs generalizing a b with
  | nil => rfl
  | cons z zs ih => simp only [List.foldl_cons, mul_assoc]; exact ih a (b * z)

/-- `listProd` on a singleton list `[a]` evaluates to `a`. -/
@[simp, grind =] theorem listProd_singleton (a : S) :
    listProd [a] (List.cons_ne_nil a []) = a := rfl

/-- `listProd` splits off the head of a list of length at least two. -/
@[simp] theorem listProd_cons_cons (a b : S) (xs : List S) :
    listProd (a :: b :: xs) (List.cons_ne_nil a (b :: xs)) =
      a * listProd (b :: xs) (List.cons_ne_nil b xs) := by
  simp only [listProd, List.tail_cons, List.head_cons, List.foldl_cons]
  exact foldl_mul_eq a b xs

/-- Semigroup list product respects list concatenation. -/
theorem listProd_append (L₁ L₂ : List S) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    listProd (L₁ ++ L₂) (List.append_ne_nil_of_left_ne_nil h₁ L₂) =
      listProd L₁ h₁ * listProd L₂ h₂ := by
  induction L₁ with
  | nil => exact (h₁ rfl).elim
  | cons a xs ih => cases xs with
    | nil => cases L₂ with
      | nil => exact (h₂ rfl).elim
      | cons b ys => simp only [List.singleton_append, listProd_cons_cons, listProd_singleton]
    | cons c cs =>
      have hxs : c :: cs ≠ [] := List.cons_ne_nil c cs
      calc listProd ((a :: c :: cs) ++ L₂) (List.append_ne_nil_of_left_ne_nil h₁ L₂)
          = a * listProd ((c :: cs) ++ L₂) (List.append_ne_nil_of_left_ne_nil hxs L₂) :=
              listProd_cons_cons a c (cs ++ L₂)
        _ = listProd (a :: c :: cs) h₁ * listProd L₂ h₂ := by
              rw [ih hxs, ← mul_assoc, ← listProd_cons_cons]

/-- Appending a single element to a nonempty list multiplies `listProd` on the right. -/
@[simp] theorem listProd_append_singleton (L : List S) (hL : L ≠ []) (b : S) :
    listProd (L ++ [b]) (List.append_ne_nil_of_left_ne_nil hL [b]) = listProd L hL * b := by
  rw [listProd_append L [b] hL (List.cons_ne_nil b []), listProd_singleton]

/-- An element belongs to `Subsemigroup.closure s` iff it is a nonempty `listProd` of elements
of `s`. -/
theorem mem_subsemigroupClosure_iff_exists_listProd {s : Set S} {a : S} :
    a ∈ Subsemigroup.closure s ↔
      ∃ (L : List S) (hL : L ≠ []), (∀ e ∈ L, e ∈ s) ∧ listProd L hL = a := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · induction ha using Subsemigroup.closure_induction with
    | mem x hx => exact ⟨[x], List.cons_ne_nil x [], fun e he ↦ by
        simp only [List.mem_singleton] at he; exact he ▸ hx, rfl⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨L₁, h₁, hs₁, hp₁⟩ := ihx; obtain ⟨L₂, h₂, hs₂, hp₂⟩ := ihy
      exact ⟨L₁ ++ L₂, List.append_ne_nil_of_left_ne_nil h₁ L₂, fun e he ↦ by
        rcases List.mem_append.mp he with h | h <;> [exact hs₁ e h; exact hs₂ e h],
        by rw [listProd_append L₁ L₂ h₁ h₂, hp₁, hp₂]⟩
  · rintro ⟨L, hL, hs, rfl⟩; induction L with
    | nil => exact (hL rfl).elim
    | cons x xs ih => cases xs with
      | nil => rw [listProd_singleton]; exact Subsemigroup.subset_closure (hs x List.mem_cons_self)
      | cons y ys =>
        rw [listProd_cons_cons]; exact (Subsemigroup.closure s).mul_mem
          (Subsemigroup.subset_closure (hs x List.mem_cons_self))
          (ih (List.cons_ne_nil y ys) fun e he ↦ hs e (List.mem_cons_of_mem x he))

end ListProd

/-! ### 2. Green Chains and FitzGerald–Hall Factorization -/

section GreenChainAndFitzGeraldHall
variable {S : Type*} [Semigroup S]

/-- **Miller–Clifford product lemma**: if $e \in E(S)$ and $x \mathrel{\mathcal{L}} e
\mathrel{\mathcal{R}} y$, then $x y \mathrel{\mathcal{R}} x$ and $x y \mathrel{\mathcal{L}} y$. -/
theorem greenR_and_greenL_mul_of_greenL_greenR {x e y : S} (he : IsIdempotentElem e)
    (hx : GreenL x e) (hy : GreenR e y) : GreenR (x * y) x ∧ GreenL (x * y) y :=
  ⟨by have h := hy.symm.mul_left x; rwa [he.mul_eq_left_of_greenLLE hx.1] at h,
   by have h := hx.mul_right y; rwa [he.mul_eq_right_of_greenRLE hy.2] at h⟩

/-- **Green-chain product lemma**: if $L$ is a nonempty list of idempotents in $S$ whose adjacent
pairs are $\mathcal{L}$- or $\mathcal{R}$-related, then `listProd L hL` is $\mathcal{R}$-related
to `L.head hL` and $\mathcal{L}$-related to `L.getLast hL`. -/
theorem greenR_and_greenL_listProd_of_chain (L : List S) (hL : L ≠ [])
    (hIdem : ∀ e ∈ L, IsIdempotentElem e)
    (hChain : ∀ (i : ℕ) (hi : i + 1 < L.length),
      GreenL L[i] L[i + 1] ∨ GreenR L[i] L[i + 1]) :
    GreenR (listProd L hL) (L.head hL) ∧ GreenL (listProd L hL) (L.getLast hL) := by
  induction L using List.reverseRecOn with
  | nil => exact (hL rfl).elim
  | append_singleton M z ih => cases M with
    | nil => simp only [List.nil_append, listProd_singleton, List.head_cons,
        List.getLast_singleton]; exact ⟨GreenR.refl z, GreenL.refl z⟩
    | cons a as =>
      have hM : a :: as ≠ [] := List.cons_ne_nil a as
      have hM_idem : ∀ e ∈ a :: as, IsIdempotentElem e :=
        fun e he ↦ hIdem e (List.mem_append_left [z] he)
      obtain ⟨ihR, ihL⟩ := ih hM hM_idem fun i hi ↦ by
        have hc := hChain i (by rw [List.length_append]; omega)
        simpa only [List.getElem_append_left (by omega : i < (a :: as).length),
          List.getElem_append_left hi] using hc
      have h_adj : GreenL ((a :: as).getLast hM) z ∨ GreenR ((a :: as).getLast hM) z := by
        have hc := hChain ((a :: as).length - 1) (by rw [List.length_append]; simp)
        have h1 : ((a :: as) ++ [z])[(a :: as).length - 1] = (a :: as).getLast hM := by
          rw [List.getElem_append_left (by simp), List.getLast_eq_getElem]
        have h2 : ((a :: as) ++ [z])[((a :: as).length - 1) + 1] = z := by
          simp_rw [show ((a :: as).length - 1) + 1 = (a :: as).length from by simp]
          rw [List.getElem_append_right (le_refl _)]; simp
        rwa [h1, h2] at hc
      rw [listProd_append_singleton (a :: as) hM z]; simp only [List.head_append_of_ne_nil hM,
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
      rcases h_adj with h_left | h_right
      · rw [(hIdem z (List.mem_append_right _ List.mem_cons_self)).mul_eq_left_of_greenLLE
          (ihL.trans h_left).1]; exact ⟨ihR, ihL.trans h_left⟩
      · obtain ⟨hR_mc, hL_mc⟩ :=
          greenR_and_greenL_mul_of_greenL_greenR (hM_idem _ (List.getLast_mem hM)) ihL h_right
        exact ⟨hR_mc.trans ihR, hL_mc⟩

/-- Products along a Green chain of idempotents remain $\mathcal{D}$-related to both endpoints. -/
theorem greenD_listProd_of_chain (L : List S) (hL : L ≠ [])
    (hIdem : ∀ e ∈ L, IsIdempotentElem e)
    (hChain : ∀ (i : ℕ) (hi : i + 1 < L.length),
      GreenL L[i] L[i + 1] ∨ GreenR L[i] L[i + 1]) :
    GreenD (listProd L hL) (L.head hL) ∧ GreenD (listProd L hL) (L.getLast hL) ∧
      GreenD (L.head hL) (L.getLast hL) := by
  obtain ⟨hR, hL'⟩ := greenR_and_greenL_listProd_of_chain L hL hIdem hChain
  exact ⟨hR.greenD, hL'.greenD, hR.symm.greenD.trans hL'.greenD⟩

/-- Specialization of `Semigroup.greenR_and_greenL_listProd_of_chain` to alternating
$\mathcal{L}/\mathcal{R}$ chains of idempotents. -/
theorem greenR_and_greenL_listProd_of_alternating (L : List S) (hL : L ≠ [])
    (hIdem : ∀ e ∈ L, IsIdempotentElem e)
    (hAlt : ∀ (i : ℕ) (hi : i + 1 < L.length),
      if Even i then GreenL L[i] L[i + 1] else GreenR L[i] L[i + 1]) :
    GreenR (listProd L hL) (L.head hL) ∧ GreenL (listProd L hL) (L.getLast hL) :=
  greenR_and_greenL_listProd_of_chain L hL hIdem fun i hi ↦ by
    have h := hAlt i hi; split_ifs at h <;> [exact Or.inl h; exact Or.inr h]

/-- Any element $\mathcal{D}$-related to an idempotent is von Neumann regular. -/
theorem isVonNeumannRegularElem_of_greenD_of_isIdempotentElem {a e : S}
    (he : IsIdempotentElem e) (hD : GreenD a e) : IsVonNeumannRegularElem a := by
  obtain ⟨c, hac, hce⟩ := hD
  have hc_reg : IsVonNeumannRegularElem c := by
    obtain ⟨v, hv⟩ := hce.2; cases v with
    | one => rw [mul_one, WithOne.coe_inj] at hv; exact hv.symm ▸ he.isVonNeumannRegularElem
    | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
               exact ⟨s, isInnerInverse_iff.mpr (by rw [hv, he.mul_eq_right_of_greenRLE hce.1])⟩
  obtain ⟨y, hy⟩ := hc_reg; obtain ⟨u, hu⟩ := hac.1; obtain ⟨w, hw⟩ := hac.2
  obtain ⟨s, hs⟩ : ∃ s : S, (y : WithOne S) * w = (s : WithOne S) := by cases w with
    | one => exact ⟨y, mul_one _⟩ | coe t => exact ⟨y * t, (WithOne.coe_mul y t).symm⟩
  refine ⟨s, isInnerInverse_iff.mpr (WithOne.coe_inj.mp ?_)⟩
  calc ((a * s * a : S) : WithOne S) = (a : WithOne S) * ((y : WithOne S) * w) * a := by
        rw [WithOne.coe_mul, WithOne.coe_mul, hs]
    _ = (u * c) * ((y : WithOne S) * (w * a)) := by rw [hu]; simp only [mul_assoc]
    _ = u * ((c * y * c : S) : WithOne S) := by
        rw [hw, WithOne.coe_mul, WithOne.coe_mul]; simp only [mul_assoc]
    _ = (a : WithOne S) := by rw [hy.eq, hu]

private lemma take_succ_prod {M : Type*} [Monoid M] (W : List M) {i : ℕ} (hi : i < W.length) :
    (W.take (i + 1)).prod = (W.take i).prod * W[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.prod_append, List.prod_singleton]

private lemma pow_mul_self_of_mul_mul_eq {M : Type*} [Monoid M] {a x : M}
    (h : a * x * a = a) (k : ℕ) : (a * x) ^ k * a = a := by
  induction k with | zero => simp | succ m ih => rw [pow_succ, mul_assoc, h, ih]

private lemma map_coe_prod_eq_listProd (L : List S) (hL : L ≠ []) :
    (L.map fun x : S ↦ (x : WithOne S)).prod = WithOne.coe (listProd L hL) := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons a xs ih => cases xs with
    | nil => simp
    | cons b ys =>
      rw [listProd_cons_cons, List.map_cons, List.prod_cons, ih (List.cons_ne_nil b ys)]
      exact (WithOne.coe_mul a (listProd (b :: ys) (List.cons_ne_nil b ys))).symm

private lemma exists_coe_of_mul_coe_mul (u : WithOne S) (x : S) (v : WithOne S) :
    ∃ s : S, u * (x : WithOne S) * v = (s : WithOne S) := by cases u with
  | one => cases v with
    | one => exact ⟨x, by rw [one_mul, mul_one]⟩
    | coe b => exact ⟨x * b, by rw [one_mul, WithOne.coe_mul]⟩
  | coe a => cases v with
    | one => exact ⟨a * x, by rw [mul_one, WithOne.coe_mul]⟩
    | coe b => exact ⟨a * x * b, by simp only [WithOne.coe_mul]⟩

private lemma mid_xax {M : Type*} [Monoid M] {x y z u : M}
    (h1 : z * u = y) (hx : x * y * x = x) (s p : M) :
    (s * x * z) * (u * x * p) = s * x * p := by
  calc (s * x * z) * (u * x * p) = s * ((x * (z * u) * x) * p) := by simp only [mul_assoc]
    _ = s * x * p := by rw [h1, hx, mul_assoc]

private lemma fitzGerald_hall_of_word {a x : S}
    (haxa : a * x * a = a) (hxax : x * a * x = x) (F : List S) (hF : F ≠ [])
    (hF_idem : ∀ e ∈ F, IsIdempotentElem e) (hF_prod : listProd F hF = a) :
    ∃ (L : List S) (hL : L ≠ []), Odd L.length ∧ (∀ e ∈ L, IsIdempotentElem e) ∧
      listProd L hL = a ∧ GreenR a (L.head hL) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        if Even i then GreenL L[i] L[i + 1] else GreenR L[i] L[i + 1]) ∧
      GreenL (L.getLast hL) a := by
  let n := F.length - 1
  have hn : F.length = n + 1 := (Nat.sub_add_cancel (List.length_pos_of_ne_nil hF)).symm
  let W : List (WithOne S) := F.map fun s : S ↦ (s : WithOne S)
  have hW_len : W.length = n + 1 := by simp [W, hn]
  have hW_prod : W.prod = (a : WithOne S) := hF_prod ▸ map_coe_prod_eq_listProd F hF
  let aW : WithOne S := (a : WithOne S); let xW : WithOne S := (x : WithOne S)
  have h_axa : aW * xW * aW = aW := by simp only [aW, xW, ← WithOne.coe_mul, haxa]
  have h_xax : xW * aW * xW = xW := by simp only [aW, xW, ← WithOne.coe_mul, hxax]
  let pref : ℕ → WithOne S := fun i ↦ (W.take i).prod
  let suff : ℕ → WithOne S := fun i ↦ (W.drop i).prod
  have h_ps : ∀ i, pref i * suff i = aW := fun i ↦ by
    dsimp only [pref, suff]; rw [← List.prod_append, List.take_append_drop, hW_prod]
  have h_pss : ∀ i < n + 1, pref (i + 1) * suff i = aW := fun i hi ↦ by
    have hiW : i < W.length := hW_len ▸ hi
    have hfi : W[i] * W[i] = W[i] := by
      rw [show W[i] = (F[i] : WithOne S) from List.getElem_map _, ← WithOne.coe_mul,
        (hF_idem F[i] (List.getElem_mem (hn ▸ hi))).eq]
    dsimp only [pref, suff]
    rw [take_succ_prod W hiW, List.drop_eq_getElem_cons hiW, List.prod_cons, mul_assoc,
      ← mul_assoc W[i] W[i], hfi, ← mul_assoc, ← take_succ_prod W hiW]; exact h_ps (i + 1)
  let gW : ℕ → WithOne S := fun i ↦ suff i * xW * pref (i + 1)
  let hW : ℕ → WithOne S := fun i ↦ suff i * xW * pref i
  let gS : ℕ → S := fun i ↦
    Classical.choose (exists_coe_of_mul_coe_mul (suff i) x (pref (i + 1)))
  let hS : ℕ → S := fun i ↦ Classical.choose (exists_coe_of_mul_coe_mul (suff i) x (pref i))
  have hgS : ∀ i, (gS i : WithOne S) = gW i := fun i ↦
    (Classical.choose_spec (exists_coe_of_mul_coe_mul (suff i) x (pref (i + 1)))).symm
  have hhS : ∀ i, (hS i : WithOne S) = hW i := fun i ↦
    (Classical.choose_spec (exists_coe_of_mul_coe_mul (suff i) x (pref i))).symm
  have h_gh : ∀ i < n + 1, gW i * hW i = hW i :=
    fun i hi ↦ mid_xax (h_pss i hi) h_xax (suff i) (pref i)
  have h_hg : ∀ i, hW i * gW i = gW i := fun i ↦ mid_xax (h_ps i) h_xax (suff i) (pref (i + 1))
  have h_gh_n : ∀ i, gW i * hW (i + 1) = gW i :=
    fun i ↦ mid_xax (h_ps (i + 1)) h_xax (suff i) (pref (i + 1))
  have h_nhg : ∀ i < n + 1, hW (i + 1) * gW i = hW (i + 1) :=
    fun i hi ↦ mid_xax (h_pss i hi) h_xax (suff (i + 1)) (pref (i + 1))
  have hs_end : suff (n + 1) = 1 := by
    dsimp only [suff]; rw [List.drop_eq_nil_of_le (by rw [hW_len]), List.prod_nil]
  have hp_end : pref (n + 1) = aW := by
    dsimp only [pref]; rw [List.take_of_length_le (by rw [hW_len]), hW_prod]
  have h_gS_idem : ∀ i < n + 1, IsIdempotentElem (gS i) := fun i hi ↦ WithOne.coe_inj.mp (by
    rw [WithOne.coe_mul, hgS]
    calc gW i * gW i = (gW i * hW (i + 1)) * gW i := by rw [h_gh_n i]
      _ = gW i := by rw [mul_assoc, h_nhg i hi, h_gh_n i])
  have h_hS_idem : ∀ i ≤ n + 1, IsIdempotentElem (hS i) := fun i hi ↦ WithOne.coe_inj.mp (by
    rw [WithOne.coe_mul, hhS]; rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · calc hW i * hW i = hW i * (gW i * hW i) := congrArg (hW i * ·) (h_gh i hlt).symm
        _ = hW i := by rw [← mul_assoc, h_hg i, h_gh i hlt]
    · dsimp only [hW]; rw [hs_end, hp_end, one_mul, ← mul_assoc (xW * aW) xW aW, h_xax])
  have h_R_hg : ∀ i < n + 1, GreenR (hS i) (gS i) := fun i hi ↦
    ⟨⟨hS i, by rw [hgS, hhS, h_gh i hi]⟩, ⟨gS i, by rw [hhS, hgS, h_hg i]⟩⟩
  have h_L_gh : ∀ i < n + 1, GreenL (gS i) (hS (i + 1)) := fun i hi ↦
    ⟨⟨gS i, by rw [hgS, hhS, h_gh_n i]⟩, ⟨hS (i + 1), by rw [hhS, hgS, h_nhg i hi]⟩⟩
  have hh0 : hW 0 = aW * xW := by
    dsimp only [hW, suff, pref]
    rw [List.drop_zero, hW_prod, List.take_zero, List.prod_nil, mul_one]
  have hh1 : hW (n + 1) = xW * aW := by dsimp only [hW]; rw [hs_end, hp_end, one_mul]
  let L : List S := List.ofFn fun k : Fin (2 * n + 1) ↦
    if Even k.val then gS (k.val / 2) else hS ((k.val + 1) / 2)
  have hL : L ≠ [] := List.ne_nil_of_length_pos (by simp [L])
  have hL_len : L.length = 2 * n + 1 := List.length_ofFn
  have hL_ev : ∀ i (hi : 2 * i < L.length), L[2 * i] = gS i := fun i hi ↦ by
    rw [List.getElem_ofFn]; simp only [show Even (2 * i) from ⟨i, by omega⟩, ↓reduceIte,
      show (2 * i) / 2 = i from by omega]
  have hL_odd : ∀ i (hi : 2 * i + 1 < L.length), L[2 * i + 1] = hS (i + 1) := fun i hi ↦ by
    rw [List.getElem_ofFn]; simp only [Nat.not_even_two_mul_add_one i, ↓reduceIte,
      show (2 * i + 1 + 1) / 2 = i + 1 from by omega]
  let LW : List (WithOne S) := L.map fun s : S ↦ (s : WithOne S)
  have hprod : ∀ k ≤ n, (LW.take (2 * k + 1)).prod = (aW * xW) ^ (k + 1) * pref (k + 1) := by
    intro k; induction k with
    | zero =>
      intro _; rw [show (2 * 0 + 1 : ℕ) = 0 + 1 from rfl, take_succ_prod LW (by simp [LW, L]),
        List.take_zero, List.prod_nil, one_mul, List.getElem_map, hL_ev 0 (by omega), hgS]
      have hs0 : suff 0 = aW := by dsimp only [suff]; rw [List.drop_zero, hW_prod]
      dsimp only [gW]; rw [hs0, pow_one]
    | succ m ih =>
      intro hm; have h1 : 2 * m + 1 < LW.length := by simp [LW, L]; omega
      have h2 : 2 * m + 2 < LW.length := by simp [LW, L]; omega
      have hL2 : L[2 * m + 2]'(by simp [LW] at h2; omega) = gS (m + 1) := by
        have hk : 2 * (m + 1) = 2 * m + 2 := by omega
        simpa only [hk] using hL_ev (m + 1) (by simp [LW] at h2; omega)
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 from by omega, take_succ_prod LW h2,
        take_succ_prod LW h1, ih (Nat.le_of_succ_le hm), List.getElem_map, List.getElem_map,
        hL_odd m (by omega), hL2, hhS, hgS, mul_assoc _ (hW (m + 1)), h_hg (m + 1)]
      calc (aW * xW) ^ (m + 1) * pref (m + 1) * (suff (m + 1) * xW * pref (m + 2)) =
            ((aW * xW) ^ (m + 1) * ((pref (m + 1) * suff (m + 1)) * xW)) * pref (m + 2) := by
              simp only [mul_assoc]
        _ = (aW * xW) ^ (m + 2) * pref (m + 2) := by rw [h_ps (m + 1), ← pow_succ]
  refine ⟨L, hL, ⟨n, hL_len⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro e he; rcases List.mem_ofFn.mp he with ⟨⟨k, hk⟩, rfl⟩
    split_ifs <;> [exact h_gS_idem (k / 2) (by omega); exact h_hS_idem ((k + 1) / 2) (by omega)]
  · apply WithOne.coe_inj.mp; rw [← map_coe_prod_eq_listProd L hL]; change LW.prod = aW
    rw [← List.take_of_length_le (by simp [LW, L] : LW.length ≤ 2 * n + 1),
      hprod n le_rfl, hp_end, pow_mul_self_of_mul_mul_eq h_axa (n + 1)]
  · rw [List.head_eq_getElem hL, hL_ev 0 (by omega)]
    exact GreenR.trans ⟨⟨aW, by change (hS 0 : WithOne S) * aW = aW; rw [hhS, hh0, h_axa]⟩,
      ⟨xW, by change aW * xW = (hS 0 : WithOne S); rw [hhS, hh0]⟩⟩
      (h_R_hg 0 (Nat.zero_lt_succ n))
  · intro i hi; rw [hL_len] at hi; rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [show Even (j + j) from ⟨j, rfl⟩, ↓reduceIte]
      simp only [← two_mul, hL_ev j (by omega), hL_odd j (by omega)]; exact h_L_gh j (by omega)
    · simp only [Nat.not_even_two_mul_add_one j, ↓reduceIte,
        show 2 * j + 1 + 1 = 2 * (j + 1) from by omega,
        hL_odd j (by omega), hL_ev (j + 1) (by omega)]; exact h_R_hg (j + 1) (by omega)
  · rw [List.getLast_eq_getElem hL]; simp only [hL_len, Nat.add_sub_cancel, hL_ev n (by omega)]
    exact (h_L_gh n (Nat.lt_succ_self n)).trans
      ⟨⟨xW, by change xW * aW = (hS (n + 1) : WithOne S); rw [hhS, hh1]⟩,
       ⟨aW, by
         change aW * (hS (n + 1) : WithOne S) = aW
         rw [hhS, hh1, ← mul_assoc, h_axa]⟩⟩

/-- **FitzGerald–Hall factorization**: if $a \in S$ is von Neumann regular and belongs to the
subsemigroup generated by the idempotents of $S$, then $a$ factors as an odd-length product
$a = e_1 \cdots e_k$ of idempotents with $a \mathrel{\mathcal{R}} e_1 \mathrel{\mathcal{L}} e_2
\mathrel{\mathcal{R}} \cdots \mathrel{\mathcal{R}} e_k \mathrel{\mathcal{L}} a$. -/
theorem fitzGerald_hall_factorization {a : S} (ha : IsVonNeumannRegularElem a)
    (hmem : a ∈ Subsemigroup.closure {e : S | IsIdempotentElem e}) :
    ∃ (L : List S) (hL : L ≠ []), Odd L.length ∧ (∀ e ∈ L, IsIdempotentElem e) ∧
      listProd L hL = a ∧ GreenR a (L.head hL) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        if Even i then GreenL L[i] L[i + 1] else GreenR L[i] L[i + 1]) ∧
      GreenL (L.getLast hL) a := by
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp ha
  rcases isSemigroupInverse_iff.mp hx with ⟨haxa, hxax⟩
  obtain ⟨F, hF, hF_idem, hF_prod⟩ := mem_subsemigroupClosure_iff_exists_listProd.mp hmem
  exact fitzGerald_hall_of_word haxa hxax F hF hF_idem hF_prod

end GreenChainAndFitzGeraldHall

/-! ### 3. Graham–Houghton Graphs -/

section GrahamHoughtonGraph

/-- Setoid on `greenDClass a` induced by Green's $\mathcal{R}$-relation. -/
def greenRDSetoid {S : Type*} [Semigroup S] (a : S) : Setoid (greenDClass a) where
  r x y := GreenR x.val y.val
  iseqv := ⟨fun x ↦ GreenR.refl x.val, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Simp characterization of `greenRDSetoid`. -/
@[simp, grind =] theorem greenRDSetoid_r {S : Type*} [Semigroup S] (a : S)
    (x y : greenDClass a) : (greenRDSetoid a).r x y ↔ GreenR x.val y.val := Iff.rfl

/-- Setoid on `greenDClass a` induced by Green's $\mathcal{L}$-relation. -/
def greenLDSetoid {S : Type*} [Semigroup S] (a : S) : Setoid (greenDClass a) where
  r x y := GreenL x.val y.val
  iseqv := ⟨fun x ↦ GreenL.refl x.val, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Simp characterization of `greenLDSetoid`. -/
@[simp, grind =] theorem greenLDSetoid_r {S : Type*} [Semigroup S] (a : S)
    (x y : greenDClass a) : (greenLDSetoid a).r x y ↔ GreenL x.val y.val := Iff.rfl

/-- Vertex type $I \sqcup J$ of the Graham–Houghton graph of $D_{e_0}$. -/
abbrev GHVertex {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S) : Type _ :=
  Quotient (greenRDSetoid e₀.val) ⊕ Quotient (greenLDSetoid e₀.val)

/-- Bipartite adjacency between $\mathcal{R}$-class and $\mathcal{L}$-class vertices of
$\mathrm{GH}(D_{e_0})$. -/
def ghAdjRL {S : Type*} [Semigroup S] {e₀ : IdempotentPoset S} :
    Quotient (greenRDSetoid e₀.val) → Quotient (greenLDSetoid e₀.val) → Prop :=
  Quotient.lift₂ (fun x y ↦ ∃ e : S, IsIdempotentElem e ∧ GreenR e x.val ∧ GreenL e y.val)
    fun _ _ _ _ hx hy ↦ propext
      ⟨fun ⟨e, he, hR, hL⟩ ↦ ⟨e, he, hR.trans hx, hL.trans hy⟩,
       fun ⟨e, he, hR, hL⟩ ↦ ⟨e, he, hR.trans hx.symm, hL.trans hy.symm⟩⟩

/-- Simp characterization of `ghAdjRL` on quotient representatives. -/
@[simp, grind =] theorem ghAdjRL_mk {S : Type*} [Semigroup S] {e₀ : IdempotentPoset S}
    (x y : greenDClass e₀.val) :
    ghAdjRL (e₀ := e₀) (Quotient.mk (greenRDSetoid e₀.val) x)
        (Quotient.mk (greenLDSetoid e₀.val) y) ↔
      ∃ e : S, IsIdempotentElem e ∧ GreenR e x.val ∧ GreenL e y.val := Iff.rfl

/-- The **Graham–Houghton graph** $\mathrm{GH}(D_{e_0})$ of an idempotent $e_0 \in E(S)$: the
bipartite simple graph on the $\mathcal{R}$- and $\mathcal{L}$-classes in $D_{e_0}$, with an edge
between $R_i$ and $L_j$ iff $R_i \cap L_j$ contains an idempotent. -/
def grahamHoughtonGraph (S : Type*) [Semigroup S] (e₀ : IdempotentPoset S) :
    SimpleGraph (GHVertex e₀) where
  Adj := Sum.elim (fun i ↦ Sum.elim (fun _ ↦ False) (ghAdjRL i))
    (fun j ↦ Sum.elim (fun i ↦ ghAdjRL i j) (fun _ ↦ False))
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u h; cases u <;> exact h⟩

section GrahamHoughtonLemmas
variable {S : Type*} [Semigroup S]

/-- Definitional unfolding of `grahamHoughtonGraph` adjacency. -/
lemma grahamHoughtonGraph_adj_def (e₀ : IdempotentPoset S) (u v : GHVertex e₀) :
    (grahamHoughtonGraph S e₀).Adj u v =
      Sum.elim (fun i ↦ Sum.elim (fun _ ↦ False) (ghAdjRL i))
        (fun j ↦ Sum.elim (fun i ↦ ghAdjRL i j) (fun _ ↦ False)) u v := rfl

@[simp, grind =] theorem grahamHoughtonGraph_adj_inl_inr (e₀ : IdempotentPoset S)
    (x y : greenDClass e₀.val) :
    (grahamHoughtonGraph S e₀).Adj (Sum.inl (Quotient.mk (greenRDSetoid e₀.val) x))
        (Sum.inr (Quotient.mk (greenLDSetoid e₀.val) y)) ↔
      ∃ e : S, IsIdempotentElem e ∧ GreenR e x.val ∧ GreenL e y.val := Iff.rfl

@[simp, grind =] theorem grahamHoughtonGraph_adj_inr_inl (e₀ : IdempotentPoset S)
    (x y : greenDClass e₀.val) :
    (grahamHoughtonGraph S e₀).Adj (Sum.inr (Quotient.mk (greenLDSetoid e₀.val) y))
        (Sum.inl (Quotient.mk (greenRDSetoid e₀.val) x)) ↔
      ∃ e : S, IsIdempotentElem e ∧ GreenR e x.val ∧ GreenL e y.val := Iff.rfl

@[simp] theorem grahamHoughtonGraph_adj_inl_inl (e₀ : IdempotentPoset S)
    (i₁ i₂ : Quotient (greenRDSetoid e₀.val)) :
    ¬ (grahamHoughtonGraph S e₀).Adj (Sum.inl i₁) (Sum.inl i₂) := fun h ↦ h

@[simp] theorem grahamHoughtonGraph_adj_inr_inr (e₀ : IdempotentPoset S)
    (j₁ j₂ : Quotient (greenLDSetoid e₀.val)) :
    ¬ (grahamHoughtonGraph S e₀).Adj (Sum.inr j₁) (Sum.inr j₂) := fun h ↦ h

/-- Each $\mathcal{H}$-class $R_x \cap L_y$ contains at most one idempotent. -/
theorem eq_of_greenR_greenL_of_isIdempotentElem {x y e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hRe : GreenR e x) (hLe : GreenL e y) (hRf : GreenR f x)
    (hLf : GreenL f y) : e = f :=
  (eq_of_mem_greenHClass_of_isIdempotentElem he
    ⟨hLf.trans hLe.symm, hRf.trans hRe.symm⟩ hf).symm

/-- An $\mathcal{R}$-class vertex and an $\mathcal{L}$-class vertex in
`Semigroup.grahamHoughtonGraph S e₀` are adjacent iff $R_x \cap L_y$ is a subgroup set. -/
theorem grahamHoughtonGraph_adj_iff_isSubgroupSet (e₀ : IdempotentPoset S)
    (x y : greenDClass e₀.val) :
    (grahamHoughtonGraph S e₀).Adj (Sum.inl (Quotient.mk (greenRDSetoid e₀.val) x))
        (Sum.inr (Quotient.mk (greenLDSetoid e₀.val) y)) ↔
      IsSubgroupSet (greenRClass x.val ∩ greenLClass y.val) := by
  obtain ⟨a, haR, haL⟩ := exists_greenL_and_greenR_iff.mp (x.property.trans y.property.symm)
  have h_eq : greenRClass x.val ∩ greenLClass y.val = greenHClass a := by
    ext z; simp only [Set.mem_inter_iff, mem_greenRClass_iff, mem_greenLClass_iff,
      mem_greenHClass_iff, greenH_iff]
    exact ⟨fun ⟨hRx, hLy⟩ ↦ ⟨hLy.trans haL.symm, hRx.trans haR⟩,
      fun ⟨hLa, hRa⟩ ↦ ⟨hRa.trans haR.symm, hLa.trans haL⟩⟩
  have hiff : (∃ e ∈ greenHClass a, IsIdempotentElem e) ↔ IsSubgroupSet (greenHClass a) :=
    (isSubgroupSet_greenHClass_tfae a).out 1 4
  rw [h_eq, grahamHoughtonGraph_adj_inl_inr, ← hiff]
  exact ⟨fun ⟨e, he, hRe, hLe⟩ ↦ ⟨e, ⟨hLe.trans haL.symm, hRe.trans haR⟩, he⟩,
    fun ⟨e, ⟨hLa, hRa⟩, he⟩ ↦ ⟨e, he, hRa.trans haR.symm, hLa.trans haL⟩⟩

/-- `Semigroup.grahamHoughtonGraph S e₀` is bipartite with parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem grahamHoughtonGraph_isBipartiteWith (e₀ : IdempotentPoset S) :
    (grahamHoughtonGraph S e₀).IsBipartiteWith
      (Set.range (Sum.inl : Quotient (greenRDSetoid e₀.val) → GHVertex e₀))
      (Set.range (Sum.inr : Quotient (greenLDSetoid e₀.val) → GHVertex e₀)) where
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩ ⟨j, h⟩; cases h)
  mem_of_adj := by
    rintro (i | j) (i' | j') h
    · exact False.elim h
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exact False.elim h

/-- `Semigroup.grahamHoughtonGraph S e₀` is a bipartite simple graph. -/
theorem grahamHoughtonGraph_isBipartite (e₀ : IdempotentPoset S) :
    (grahamHoughtonGraph S e₀).IsBipartite :=
  SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
    ⟨_, _, grahamHoughtonGraph_isBipartiteWith e₀⟩

/-- **Connectedness of Graham–Houghton graphs**: if $S$ is generated by its idempotents, then
`Semigroup.grahamHoughtonGraph S e₀` is connected for every idempotent $e_0 \in E(S)$. -/
theorem grahamHoughtonGraph_connected (e₀ : IdempotentPoset S)
    (hGen : Subsemigroup.closure {e : S | IsIdempotentElem e} = ⊤) :
    (grahamHoughtonGraph S e₀).Connected := by
  let G := grahamHoughtonGraph S e₀
  let mkR : ∀ {x : S}, GreenD x e₀.val → Quotient (greenRDSetoid e₀.val) :=
    fun hx ↦ Quotient.mk (greenRDSetoid e₀.val) ⟨_, hx⟩
  let mkL : ∀ {x : S}, GreenD x e₀.val → Quotient (greenLDSetoid e₀.val) :=
    fun hx ↦ Quotient.mk (greenLDSetoid e₀.val) ⟨_, hx⟩
  have hReachRL : ∀ (x y : greenDClass e₀.val),
      G.Reachable (Sum.inl (Quotient.mk (greenRDSetoid e₀.val) x))
        (Sum.inr (Quotient.mk (greenLDSetoid e₀.val) y)) := by
    intro x y; obtain ⟨a, hxaR, hayL⟩ :=
        exists_greenL_and_greenR_iff.mp (x.property.trans y.property.symm)
    have haD : GreenD a e₀.val := hxaR.symm.greenD.trans x.property
    obtain ⟨L, hL, hOdd, hIdem, _, hRa_head, hAlt, hL_last_a⟩ := fitzGerald_hall_factorization
      (isVonNeumannRegularElem_of_greenD_of_isIdempotentElem e₀.isIdempotent haD)
      (hGen ▸ Subsemigroup.mem_top a)
    have hD : ∀ i (hi : i < L.length), GreenD L[i] e₀.val := by
      intro i; induction i with
      | zero => intro _; exact ((List.head_eq_getElem hL).symm ▸ hRa_head.symm).greenD.trans haD
      | succ m ih => intro hi; have hc := hAlt m hi; split_ifs at hc <;>
          exact hc.symm.greenD.trans (ih (Nat.lt_of_succ_lt hi))
    have h_walk : ∀ k (hk : k < L.length),
        G.Reachable (Sum.inl (Quotient.mk (greenRDSetoid e₀.val) x))
          (if Even k then Sum.inr (mkL (hD k hk)) else Sum.inl (mkR (hD k hk))) := by
      intro k; induction k with
      | zero =>
        intro hk; simp only [Even.zero, ↓reduceIte]; exact SimpleGraph.Adj.reachable
          ((grahamHoughtonGraph_adj_inl_inr e₀ x ⟨L[0], hD 0 hk⟩).mpr
            ⟨L[0], hIdem L[0] (List.getElem_mem hk),
              ((List.head_eq_getElem hL).symm ▸ hRa_head.symm).trans hxaR.symm, GreenL.refl _⟩)
      | succ m ih =>
        intro hm1; have hm : m < L.length := Nat.lt_of_succ_lt hm1
        have h_prev := ih hm; have hc := hAlt m hm1
        rcases Nat.even_or_odd m with hm_ev | hm_odd
        · simp only [hm_ev, ↓reduceIte, Nat.not_even_iff_odd.mpr hm_ev.add_one] at h_prev hc ⊢
          exact h_prev.trans (SimpleGraph.Adj.reachable (by
            rw [show mkL (hD m hm) = mkL (hD (m + 1) hm1) from Quotient.sound hc]
            exact (grahamHoughtonGraph_adj_inr_inl e₀ _ _).mpr ⟨L[m + 1],
              hIdem L[m + 1] (List.getElem_mem hm1), GreenR.refl _, GreenL.refl _⟩))
        · simp only [Nat.not_even_iff_odd.mpr hm_odd, ↓reduceIte,
              hm_odd.add_one] at h_prev hc ⊢
          exact h_prev.trans (SimpleGraph.Adj.reachable (by
            rw [show mkR (hD m hm) = mkR (hD (m + 1) hm1) from Quotient.sound hc]
            exact (grahamHoughtonGraph_adj_inl_inr e₀ _ _).mpr ⟨L[m + 1],
              hIdem L[m + 1] (List.getElem_mem hm1), GreenR.refl _, GreenL.refl _⟩))
    have hlt : L.length - 1 < L.length := Nat.sub_lt (List.length_pos_of_ne_nil hL) Nat.one_pos
    have h_end := h_walk (L.length - 1) hlt
    simp only [show Even (L.length - 1) by obtain ⟨t, ht⟩ := hOdd; exact ⟨t, by omega⟩,
      ↓reduceIte] at h_end
    rwa [show mkL (hD (L.length - 1) hlt) = Quotient.mk (greenLDSetoid e₀.val) y from
      Quotient.sound (((List.getLast_eq_getElem hL).symm ▸ hL_last_a).trans hayL)] at h_end
  let v₀ : greenDClass e₀.val := ⟨e₀.val, GreenD.refl e₀.val⟩
  have : Nonempty (GHVertex e₀) := ⟨Sum.inl (Quotient.mk (greenRDSetoid e₀.val) v₀)⟩
  refine ⟨fun u v ↦ ?_⟩; rcases u with i | j <;> rcases v with i' | j'
  · exact Quotient.inductionOn₂ i i' fun x x' ↦ (hReachRL x v₀).trans (hReachRL x' v₀).symm
  · exact Quotient.inductionOn₂ i j' hReachRL
  · exact Quotient.inductionOn₂ j i' fun y x' ↦ (hReachRL x' y).symm
  · exact Quotient.inductionOn₂ j j' fun y y' ↦ (hReachRL v₀ y).symm.trans (hReachRL v₀ y')

end GrahamHoughtonLemmas

end GrahamHoughtonGraph

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses

/-- Positive `[Nontrivial]` witness: in the $4$-element rectangular band
`LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)`, the Graham–Houghton graph of an
idempotent is connected and has adjacent distinct $\mathcal{R}$- and $\mathcal{L}$-class
vertices. -/
theorem exists_nontrivial_grahamHoughtonGraph_connected :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S) (e₀ : IdempotentPoset S)
      (u : GHVertex e₀) (v : GHVertex e₀),
      u ≠ v ∧ (grahamHoughtonGraph S e₀).Connected ∧
        (grahamHoughtonGraph S e₀).Adj u v := by
  let S := LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)
  let e00 : S := (⟨0⟩, ⟨0⟩)
  let e11 : S := (⟨1⟩, ⟨1⟩)
  let e01 : S := (⟨0⟩, ⟨1⟩)
  let e₀ : IdempotentPoset S := ⟨e00, rfl⟩
  have hGen : Subsemigroup.closure {e : S | IsIdempotentElem e} = ⊤ :=
    SetLike.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ Subsemigroup.subset_closure rfl⟩
  have hD : GreenD e11 e₀.val := by
    refine ⟨e01, ?_, ?_⟩
    · exact ⟨⟨e11, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩,
        ⟨e01, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩⟩
    · exact ⟨⟨e01, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩,
        ⟨e00, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩⟩
  let u : GHVertex e₀ :=
    Sum.inl (Quotient.mk (greenRDSetoid e₀.val) ⟨e₀.val, GreenD.refl e₀.val⟩)
  let v : GHVertex e₀ := Sum.inr (Quotient.mk (greenLDSetoid e₀.val) ⟨e11, hD⟩)
  refine ⟨S, inferInstance, inferInstance, e₀, u, v,
    (fun h ↦ by dsimp [u, v] at h; exact Sum.inl_ne_inr h),
    grahamHoughtonGraph_connected e₀ hGen, ?_⟩
  rw [grahamHoughtonGraph_adj_inl_inr]
  refine ⟨e01, rfl, ?_, ?_⟩
  · exact ⟨⟨e01, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩,
      ⟨e00, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩⟩
  · exact ⟨⟨e01, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩,
      ⟨e11, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩⟩

/-- Concrete `[Nontrivial]` separation witness on `Function.End (Fin 3)`: the Graham–Houghton
graph of a rank-$2$ idempotent has both an adjacent edge and a non-adjacent pair of opposite-part
vertices `(Sum.inl _, Sum.inr _)`. -/
theorem exists_nontrivial_grahamHoughtonGraph_adj_and_not_adj :
    ∃ (e₀ : IdempotentPoset (Function.End (Fin 3)))
      (x y : greenDClass e₀.val),
      Nontrivial (Function.End (Fin 3)) ∧
      (grahamHoughtonGraph (Function.End (Fin 3)) e₀).Adj
        (Sum.inl (Quotient.mk (greenRDSetoid e₀.val) x))
        (Sum.inr (Quotient.mk (greenLDSetoid e₀.val) x)) ∧
      ¬ (grahamHoughtonGraph (Function.End (Fin 3)) e₀).Adj
        (Sum.inl (Quotient.mk (greenRDSetoid e₀.val) x))
        (Sum.inr (Quotient.mk (greenLDSetoid e₀.val) y)) := by
  let f₀ : Function.End (Fin 3) := fun | 0 => 0 | 1 => 1 | 2 => 0
  let f₁ : Function.End (Fin 3) := fun | 0 => 1 | 1 => 1 | 2 => 2
  let a : Function.End (Fin 3) := fun | 0 => 0 | 1 => 0 | 2 => 1
  let s₁ : Function.End (Fin 3) := fun | 0 => 0 | 1 => 2 | 2 => 0
  let s₂ : Function.End (Fin 3) := fun | 0 => 1 | 1 => 2 | 2 => 0
  let u₂ : Function.End (Fin 3) := fun | 0 => 0 | 1 => 0 | 2 => 1
  have hf₀ : IsIdempotentElem f₀ := funext (by decide)
  have hf₁ : IsIdempotentElem f₁ := funext (by decide)
  have hD : GreenD f₁ f₀ := by
    refine ⟨a, ?_, ?_⟩
    · exact ⟨⟨s₂, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact funext (by decide)⟩,
        ⟨u₂, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact funext (by decide)⟩⟩
    · exact ⟨⟨a, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact funext (by decide)⟩,
        ⟨s₁, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact funext (by decide)⟩⟩
  let e₀ : IdempotentPoset (Function.End (Fin 3)) := ⟨f₀, hf₀⟩
  let x : greenDClass e₀.val := ⟨f₀, GreenD.refl f₀⟩
  let y : greenDClass e₀.val := ⟨f₁, hD⟩
  refine ⟨e₀, x, y,
    ⟨⟨f₀, f₁, fun h ↦
      absurd (congrFun h 0) (by dsimp [f₀, f₁]; decide)⟩⟩, ?_, ?_⟩
  · exact (grahamHoughtonGraph_adj_inl_inr e₀ x x).mpr
      ⟨f₀, hf₀, GreenR.refl f₀, GreenL.refl f₀⟩
  · intro hadj
    obtain ⟨e, he, hRe, hLe⟩ := (grahamHoughtonGraph_adj_inl_inr e₀ x y).mp hadj
    have h_f0e : f₀ * e = e := hf₀.mul_eq_right_of_greenRLE hRe.1
    have h_ef1 : e * f₁ = e := hf₁.mul_eq_left_of_greenLLE hLe.1
    have h01 : e 0 = e 1 := by
      have h0 := congrFun h_ef1 0; have h1 := congrFun h_ef1 1
      change e (f₁ 0) = e 0 at h0; change e (f₁ 1) = e 1 at h1
      simpa [f₁] using h0.symm.trans h1
    have he_val : ∀ z : Fin 3, e z = 0 ∨ e z = 1 := fun z ↦ by
      have hz := congrFun h_f0e z; change f₀ (e z) = e z at hz
      match h : e z with
      | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl | 2 => exfalso; simp [f₀, h] at hz
    have h20 : e 2 = e 0 := by
      rcases he_val 2 with h2z | h2o
      · calc e 2 = e (e 2) := (congrFun he.eq 2).symm
          _ = e 0 := by rw [h2z]
      · calc e 2 = e (e 2) := (congrFun he.eq 2).symm
          _ = e 1 := by rw [h2o]
          _ = e 0 := h01.symm
    have hconst : ∀ z : Fin 3, e z = e 0 := fun z ↦ by
      fin_cases z <;> first | rfl | exact h01.symm | exact h20
    obtain ⟨u, hu⟩ := hRe.2; cases u with
    | one =>
      rw [mul_one, WithOne.coe_inj] at hu
      have h_eq : f₀ 0 = f₀ 1 := calc
        f₀ 0 = e 0 := (congrFun hu 0).symm
        _ = e 1 := h01
        _ = f₀ 1 := congrFun hu 1
      exact absurd h_eq (by dsimp [f₀]; decide)
    | coe u =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      have h_eq : f₀ 0 = f₀ 1 := calc
        f₀ 0 = e (u 0) := (congrFun hu 0).symm
        _ = e 0 := hconst (u 0)
        _ = e (u 1) := (hconst (u 1)).symm
        _ = f₀ 1 := congrFun hu 1
      exact absurd h_eq (by dsimp [f₀]; decide)

end NontrivialWitnesses

end Semigroup
