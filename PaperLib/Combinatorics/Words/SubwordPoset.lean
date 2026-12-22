module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Sort

/-!
# The Subword Poset, Normal Subword Embeddings, and Björner's Möbius Formula

This module formalizes the subword partial order on finite words over an alphabet $\alpha$,
bundled subword embeddings and their bijection with index subsets, Björner's normal subword
embeddings, and Björner's signed enumeration formula for the incidence-algebra Möbius function
of subword order.

## Main declarations

- `Subword`, `Subword.toSubword`, `Subword.ofSubword`, `Subword.length`: type synonym for `List α`
  equipped with the scattered subsequence partial order (`List.Sublist`), least element `⊥`, and
  `LocallyFiniteOrder` / `LocallyFiniteOrderBot` instances.
- `SubwordEmbedding`, `SubwordEmbedding.refl`, `SubwordEmbedding.trans`, `SubwordEmbedding.img`:
  bundled order-preserving index embeddings `Fin u.length ↪o Fin w.length` matching letters of $u$
  inside $w$, with `DecidableEq` and computable `Fintype` instances.
- `Subword.extract`, `Subword.extractEmb`, `Subword.finsetEquivSigmaEmbedding`,
  `Subword.le_iff_nonempty_embedding`: subword extraction along `S : Finset (Fin w.length)`, the
  canonical bijection with `Σ u, SubwordEmbedding u w`, and the embedding criterion for `u ≤ w`.
- `SubwordEmbedding.IsNormal`, `Subword.repeatedPositions`, `Subword.normalEmbeddings`,
  `Subword.normalEmbeddingCount`: Björner's normal subword embeddings.
- `Subword.mu_eq_neg_one_pow_mul_normalEmbeddingCount`: Björner's subword Möbius formula
  $\mu_R(u, w) = (-1)^{|w| - |u|} \mathrm{NE}(u, w)$ over any ring $R$.

## References

* Pranjal Jain, Shuo Li, *On the Partial Sum of Subword-Counting Sequences*, arXiv:2411.09819
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped List

/-- Type synonym for `List α` equipped with the subword partial order `u ≤ w ↔ u <+ w`. -/
def Subword (α : Type*) : Type _ := List α

namespace Subword

variable {α β γ : Type*}

/-- Canonical equivalence from `List α` to `Subword α`. -/
@[match_pattern] def toSubword : List α ≃ Subword α := Equiv.refl _

/-- Canonical equivalence from `Subword α` to `List α`. -/
@[match_pattern] def ofSubword : Subword α ≃ List α := Equiv.refl _

@[simp, grind =] lemma toSubword_symm_eq : (@toSubword α).symm = ofSubword := rfl

@[simp, grind =] lemma ofSubword_symm_eq : (@ofSubword α).symm = toSubword := rfl

@[simp, grind =] lemma toSubword_ofSubword (w : Subword α) : toSubword (ofSubword w) = w := rfl

@[simp, grind =] lemma ofSubword_toSubword (l : List α) : ofSubword (toSubword l) = l := rfl

lemma toSubword_inj {l₁ l₂ : List α} : toSubword l₁ = toSubword l₂ ↔ l₁ = l₂ := Iff.rfl

lemma ofSubword_inj {u w : Subword α} : ofSubword u = ofSubword w ↔ u = w := Iff.rfl

/-- Recursor for `Subword α` reducing properties of `w : Subword α` to `toSubword l`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected def rec {motive : Subword α → Sort*} (ofList : ∀ l : List α, motive (toSubword l))
    (w : Subword α) : motive w := ofList (ofSubword w)

@[simp] lemma forall_iff {p : Subword α → Prop} : (∀ w, p w) ↔ ∀ l, p (toSubword l) := Iff.rfl

@[simp] lemma exists_iff {p : Subword α → Prop} : (∃ w, p w) ↔ ∃ l, p (toSubword l) := Iff.rfl

/-- Length $|w|$ of a word $w$ in `Subword α`. -/
def length (w : Subword α) : ℕ := (ofSubword w).length

lemma length_def (w : Subword α) : w.length = (ofSubword w).length := rfl

@[simp, grind =] lemma length_toSubword (l : List α) : (toSubword l).length = l.length := rfl

@[simp, grind =] lemma length_ofSubword (w : Subword α) : (ofSubword w).length = w.length := (rfl)

/-- Default empty word instance on `Subword α`. -/
instance instInhabited : Inhabited (Subword α) := ⟨toSubword []⟩

/-- For any nonempty alphabet $\alpha$, the subword poset `Subword α` is nontrivial. -/
instance instNontrivial [Nonempty α] : Nontrivial (Subword α) :=
  let ⟨a⟩ := ‹Nonempty α›; ⟨⟨toSubword [], toSubword [a], fun h ↦ by cases toSubword_inj.mp h⟩⟩

/-- Decidable equality on `Subword α` inherited from `List α`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (Subword α) :=
  inferInstanceAs (DecidableEq (List α))

/-- Partial order on `Subword α` defined by `u ≤ w ↔ u.ofSubword <+ w.ofSubword`. -/
instance instPartialOrder : PartialOrder (Subword α) where
  le u w := u.ofSubword <+ w.ofSubword
  le_refl u := List.Sublist.refl u.ofSubword
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := ofSubword_inj.mp (h₁.antisymm h₂)

@[simp, grind =] lemma le_iff {u w : Subword α} : u ≤ w ↔ u.ofSubword <+ w.ofSubword := Iff.rfl

@[grind =] lemma toSubword_le_toSubword {l₁ l₂ : List α} : toSubword l₁ ≤ toSubword l₂ ↔ l₁ <+ l₂ :=
  Iff.rfl

/-- Decidable subword relation on `Subword α` when equality on $\alpha$ is decidable. -/
instance instDecidableLE [DecidableEq α] : DecidableLE (Subword α) :=
  fun u w ↦ inferInstanceAs (Decidable (u.ofSubword <+ w.ofSubword))

/-- Least element `⊥ = toSubword []` of `Subword α`. -/
instance instOrderBot : OrderBot (Subword α) where
  bot := toSubword []
  bot_le w := List.nil_sublist w.ofSubword

@[simp, grind =] lemma ofSubword_bot : ofSubword (⊥ : Subword α) = [] := rfl

@[simp, grind =] lemma toSubword_nil : toSubword ([] : List α) = ⊥ := rfl

@[simp, grind =] lemma length_bot : (⊥ : Subword α).length = 0 := rfl

@[simp, grind =] lemma length_eq_zero_iff {w : Subword α} : w.length = 0 ↔ w = ⊥ := by
  rw [← length_ofSubword, List.length_eq_zero_iff, ← ofSubword_bot, ofSubword_inj]

/-- If $u \le w$ in `Subword α`, then $|u| \le |w|$. -/
lemma length_le_of_le {u w : Subword α} (h : u ≤ w) : u.length ≤ w.length := h.length_le

/-- If $u \le w$ in `Subword α` and $|w| \le |u|$, then $u = w$. -/
lemma eq_of_le_of_length_le {u w : Subword α} (h : u ≤ w) (hlen : w.length ≤ u.length) : u = w :=
  ofSubword_inj.mp (h.eq_of_length_le hlen)

/-- Strict inequality $u < w$ in `Subword α` holds if and only if $u \le w$ and $|u| < |w|$. -/
lemma lt_iff_le_and_length_lt {u w : Subword α} : u < w ↔ u ≤ w ∧ u.length < w.length :=
  ⟨fun h ↦ ⟨h.le, lt_of_le_of_ne (length_le_of_le h.le) fun heq ↦
    h.ne (eq_of_le_of_length_le h.le heq.ge)⟩,
   fun ⟨hle, hlt⟩ ↦ lt_of_le_of_ne hle (by rintro rfl; exact lt_irrefl _ hlt)⟩

lemma length_lt_of_lt {u w : Subword α} (h : u < w) : u.length < w.length :=
  (lt_iff_le_and_length_lt.mp h).2

/-- Finset of all subwords $u \le w$ of a word $w \in \mathrm{Subword}\,\alpha$. -/
def subwordFinsetIic [DecidableEq α] (w : Subword α) : Finset (Subword α) :=
  w.ofSubword.sublists.toFinset.map toSubword.toEmbedding

lemma subwordFinsetIic_def [DecidableEq α] (w : Subword α) :
    subwordFinsetIic w = w.ofSubword.sublists.toFinset.map toSubword.toEmbedding := rfl

@[simp, grind =] lemma mem_subwordFinsetIic [DecidableEq α] {u w : Subword α} :
    u ∈ subwordFinsetIic w ↔ u ≤ w := by simp [subwordFinsetIic]

/-- Every closed interval $[u, w]$ in `Subword α` is finite when $\alpha$ has decidable equality. -/
instance instLocallyFiniteOrder [DecidableEq α] : LocallyFiniteOrder (Subword α) :=
  LocallyFiniteOrder.ofIcc (Subword α)
    (fun u w ↦ (subwordFinsetIic w).filter (u ≤ ·)) (fun _ _ _ ↦ by simp [and_comm])

/-- Every principal ideal $(\leftarrow, w]$ in `Subword α` is finite when $\alpha$ has decidable
equality. -/
instance instLocallyFiniteOrderBot [DecidableEq α] : LocallyFiniteOrderBot (Subword α) :=
  LocallyFiniteOrderBot.ofIic (Subword α) subwordFinsetIic (fun _ _ ↦ mem_subwordFinsetIic)

/-- Letterwise action of a map $f : \alpha \to \beta$ on `Subword α`. -/
def map (f : α → β) (w : Subword α) : Subword β := toSubword (w.ofSubword.map f)

lemma map_def (f : α → β) (w : Subword α) : w.map f = toSubword (w.ofSubword.map f) := rfl

@[simp, grind =] lemma map_toSubword (f : α → β) (l : List α) :
    (toSubword l).map f = toSubword (l.map f) := rfl

@[simp, grind =] lemma ofSubword_map (f : α → β) (w : Subword α) :
    (w.map f).ofSubword = w.ofSubword.map f := rfl

@[simp, grind =] lemma length_map (f : α → β) (w : Subword α) : (w.map f).length = w.length := by
  simp [map]

@[simp] lemma map_bot (f : α → β) : (⊥ : Subword α).map f = ⊥ := rfl

/-- The identity map on $\alpha$ acts as the identity on `Subword α`. -/
@[simp] lemma map_id (w : Subword α) : w.map id = w := by cases w; simp

/-- Functorial composition of letterwise maps on `Subword α`. -/
lemma map_comp (g : β → γ) (f : α → β) (w : Subword α) : (w.map f).map g = w.map (g ∘ f) := by
  cases w; simp [List.map_map]

/-- Letterwise maps preserve the subword order. -/
lemma map_mono (f : α → β) : Monotone (map f) := fun _ _ h ↦ h.map f

/-- An injective alphabet map reflects and preserves the subword order. -/
lemma map_le_map_iff {f : α → β} (hf : Function.Injective f) {u w : Subword α} :
    u.map f ≤ w.map f ↔ u ≤ w := by
  refine ⟨fun h ↦ ?_, fun h ↦ map_mono f h⟩
  obtain ⟨l', hl', heq⟩ := List.sublist_map_iff.mp h
  rwa [le_iff, List.map_injective_iff.mpr hf heq]

end Subword

export Subword (toSubword ofSubword)

/-- Strictly order-preserving map `Fin u.length ↪o Fin w.length` matching letters of $u$ in $w$. -/
structure SubwordEmbedding {α : Type*} (u w : Subword α) where
  /-- Underlying order-preserving index embedding `Fin u.length ↪o Fin w.length`. -/
  toOrderEmbedding : Fin u.length ↪o Fin w.length
  /-- Letter-matching condition `w[toOrderEmbedding i] = u[i]` at every index $i$ of $u$. -/
  get_eq : ∀ i : Fin u.length, w.ofSubword[toOrderEmbedding i] = u.ofSubword[i]

namespace SubwordEmbedding

variable {α : Type*} {u v w : Subword α}

/-- Coercion of a `SubwordEmbedding u w` to an index function `Fin u.length → Fin w.length`. -/
instance instFunLike : FunLike (SubwordEmbedding u w) (Fin u.length) (Fin w.length) where
  coe e := e.toOrderEmbedding
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; ext i; exact congrArg Fin.val (congrFun h i)

@[ext] lemma ext {e₁ e₂ : SubwordEmbedding u w} (h : ∀ i : Fin u.length, e₁ i = e₂ i) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toOrderEmbedding (e : SubwordEmbedding u w) : ⇑e.toOrderEmbedding = ⇑e :=
  rfl

@[simp, grind =] lemma apply_mk (f : Fin u.length ↪o Fin w.length)
    (hf : ∀ i : Fin u.length, w.ofSubword[f i] = u.ofSubword[i]) (i : Fin u.length) :
    (⟨f, hf⟩ : SubwordEmbedding u w) i = f i := rfl

lemma strictMono (e : SubwordEmbedding u w) : StrictMono e := e.toOrderEmbedding.strictMono

lemma injective (e : SubwordEmbedding u w) : Function.Injective e := e.toOrderEmbedding.injective

lemma getElem_apply (e : SubwordEmbedding u w) (i : Fin u.length) :
    w.ofSubword[e i] = u.ofSubword[i] := e.get_eq i

@[simp] lemma getElem_val_apply (e : SubwordEmbedding u w) (i : Fin u.length) :
    w.ofSubword[(e i : ℕ)] = u.ofSubword[(i : ℕ)] := e.get_eq i

/-- Computable decidable equality on `SubwordEmbedding u w` via pointwise equality. -/
instance instDecidableEq : DecidableEq (SubwordEmbedding u w) :=
  fun e₁ e₂ ↦ decidable_of_iff (∀ i, e₁ i = e₂ i) SubwordEmbedding.ext_iff.symm

/-- Identity subword embedding of a word $w$ into itself. -/
def refl (w : Subword α) : SubwordEmbedding w w := ⟨RelEmbedding.refl _, fun _ ↦ rfl⟩

lemma refl_def (w : Subword α) : SubwordEmbedding.refl w = ⟨RelEmbedding.refl _, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma refl_apply (w : Subword α) (i : Fin w.length) :
    SubwordEmbedding.refl w i = i := rfl

/-- Default identity embedding on `SubwordEmbedding w w`. -/
instance instInhabited (w : Subword α) : Inhabited (SubwordEmbedding w w) := ⟨.refl w⟩

/-- Composition of subword embeddings $u \hookrightarrow v$ and $v \hookrightarrow w$. -/
def trans (e₁ : SubwordEmbedding u v) (e₂ : SubwordEmbedding v w) : SubwordEmbedding u w :=
  ⟨e₁.toOrderEmbedding.trans e₂.toOrderEmbedding,
    fun i ↦ (e₂.getElem_apply (e₁ i)).trans (e₁.getElem_apply i)⟩

lemma trans_def (e₁ : SubwordEmbedding u v) (e₂ : SubwordEmbedding v w) :
    e₁.trans e₂ = ⟨e₁.toOrderEmbedding.trans e₂.toOrderEmbedding,
      fun i ↦ (e₂.getElem_apply (e₁ i)).trans (e₁.getElem_apply i)⟩ := rfl

@[simp, grind =] lemma trans_apply (e₁ : SubwordEmbedding u v) (e₂ : SubwordEmbedding v w)
    (i : Fin u.length) : e₁.trans e₂ i = e₂ (e₁ i) := rfl

/-- Reindexing a subword embedding along an equality of source words $u_1 = u_2$. -/
def castLeft {u₁ u₂ : Subword α} (h : u₁ = u₂) (e : SubwordEmbedding u₁ w) :
    SubwordEmbedding u₂ w :=
  ⟨(Fin.castOrderIso (congrArg Subword.length h.symm)).toOrderEmbedding.trans e.toOrderEmbedding,
    fun i ↦ by subst h; exact e.getElem_apply i⟩

@[simp] lemma castLeft_rfl (e : SubwordEmbedding u w) : e.castLeft rfl = e := by ext; rfl

lemma sigma_mk_castLeft {u₁ u₂ : Subword α} (h : u₁ = u₂) (e : SubwordEmbedding u₁ w) :
    (⟨u₂, e.castLeft h⟩ : Σ x : Subword α, SubwordEmbedding x w) = ⟨u₁, e⟩ := by subst h; simp

/-- Image finset $\mathrm{Img}(e) \subseteq \mathrm{Fin}\,|w|$ of a subword embedding. -/
def img (e : SubwordEmbedding u w) : Finset (Fin w.length) :=
  Finset.univ.map e.toOrderEmbedding.toEmbedding

lemma img_def (e : SubwordEmbedding u w) : e.img = Finset.univ.map e.toOrderEmbedding.toEmbedding :=
  rfl

@[simp, grind =] lemma mem_img {e : SubwordEmbedding u w} {j : Fin w.length} :
    j ∈ e.img ↔ ∃ i : Fin u.length, e i = j := by simp [img]

lemma apply_mem_img (e : SubwordEmbedding u w) (i : Fin u.length) : e i ∈ e.img :=
  mem_img.mpr ⟨i, rfl⟩

@[simp, grind =] lemma card_img (e : SubwordEmbedding u w) : e.img.card = u.length := by simp [img]

@[simp] lemma img_refl (w : Subword α) : (SubwordEmbedding.refl w).img = Finset.univ := by ext; simp

lemma img_trans_subset (e₁ : SubwordEmbedding u v) (e₂ : SubwordEmbedding v w) :
    (e₁.trans e₂).img ⊆ e₂.img :=
  fun _ hj ↦ let ⟨i, hi⟩ := mem_img.mp hj; hi ▸ apply_mem_img e₂ (e₁ i)

lemma toOrderEmbedding_eq_orderEmbOfFin (e : SubwordEmbedding u w) :
    e.toOrderEmbedding = e.img.orderEmbOfFin e.card_img :=
  Finset.orderEmbOfFin_unique' e.card_img e.apply_mem_img

lemma img_injective : Function.Injective (@img α u w) := fun e₁ e₂ h ↦ by
  have hord : e₁.toOrderEmbedding = e₂.toOrderEmbedding := by
    rw [e₁.toOrderEmbedding_eq_orderEmbOfFin, e₂.toOrderEmbedding_eq_orderEmbOfFin]; ext i; simp [h]
  exact SubwordEmbedding.ext fun i ↦ congrArg (fun f : Fin u.length ↪o Fin w.length ↦ f i) hord

end SubwordEmbedding

namespace Subword

variable {α : Type*}

/-- Subword $w|_S$ extracted from $w$ at an index subset $S \subseteq \mathrm{Fin}\,|w|$. -/
def extract (w : Subword α) (S : Finset (Fin w.length)) : Subword α :=
  toSubword (List.ofFn fun i : Fin S.card ↦ w.ofSubword[S.orderEmbOfFin rfl i])

lemma extract_def (w : Subword α) (S : Finset (Fin w.length)) :
    w.extract S = toSubword (List.ofFn fun i : Fin S.card ↦ w.ofSubword[S.orderEmbOfFin rfl i]) :=
  rfl

@[simp, grind =] lemma length_extract (w : Subword α) (S : Finset (Fin w.length)) :
    (w.extract S).length = S.card := by simp [extract]

lemma extract_eq_filter_finRange (w : Subword α) (S : Finset (Fin w.length)) :
    w.extract S =
      toSubword (((List.finRange w.length).filter (· ∈ S)).map fun j ↦ w.ofSubword[j]) := by
  have hp : List.Pairwise (· < ·) (List.finRange w.length) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by simpa using hij
  have hsort : S.sort (· ≤ ·) = (List.finRange w.length).filter (· ∈ S) := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _))
      S.sortedLT_sort.pairwise (hp.filter _) ?_
    rw [List.perm_ext_iff_of_nodup (S.sort_nodup _) ((List.nodup_finRange w.length).filter _)]; simp
  rw [← hsort, ← Finset.listMap_orderEmbOfFin_finRange S rfl, List.map_map, extract,
    List.ofFn_eq_map]; rfl

/-- Canonical subword embedding of $w|_S$ into $w$ with image $S$. -/
def extractEmb (w : Subword α) (S : Finset (Fin w.length)) : SubwordEmbedding (w.extract S) w where
  toOrderEmbedding := S.orderEmbOfFin (w.length_extract S).symm
  get_eq i := by
    have hidx : S.orderEmbOfFin (w.length_extract S).symm i =
        S.orderEmbOfFin rfl ⟨i, by simpa using i.isLt⟩ := by simp [Finset.orderEmbOfFin_apply]
    have hrhs : (w.extract S).ofSubword[i] =
        w.ofSubword[S.orderEmbOfFin rfl ⟨i, by simpa using i.isLt⟩] := by
      rw [Fin.getElem_fin]; simp [extract]
    exact (congrArg (fun k : Fin w.length ↦ w.ofSubword[k]) hidx).trans hrhs.symm

@[simp, grind =] lemma img_extractEmb (w : Subword α) (S : Finset (Fin w.length)) :
    (w.extractEmb S).img = S := by simp [SubwordEmbedding.img, extractEmb]

@[simp, grind =] lemma extract_img {u w : Subword α} (e : SubwordEmbedding u w) :
    w.extract e.img = u := by
  apply ofSubword_inj.mp
  refine List.ext_getElem (by simp) fun n hn₁ hn₂ ↦ ?_
  have he : e.img.orderEmbOfFin rfl ⟨n, by simpa using hn₁⟩ = e ⟨n, hn₂⟩ := by
    simpa [Finset.orderEmbOfFin_apply] using
      congrArg (fun f : Fin u.length ↪o Fin w.length ↦ f ⟨n, hn₂⟩)
        e.toOrderEmbedding_eq_orderEmbOfFin.symm
  simp [extract, he]

@[simp] lemma castLeft_extractEmb_img {u w : Subword α} (e : SubwordEmbedding u w) :
    (w.extractEmb e.img).castLeft (extract_img e) = e := by
  apply SubwordEmbedding.img_injective
  have himg : ∀ (u' : Subword α) (hu : w.extract e.img = u')
      (f : SubwordEmbedding (w.extract e.img) w), (f.castLeft hu).img = f.img := by
    rintro _ rfl _; simp
  rw [himg u (extract_img e) (w.extractEmb e.img), img_extractEmb]

/-- Canonical bijection between index subsets $S \subseteq \mathrm{Fin}\,|w|$ and pairs $(u, e)$. -/
def finsetEquivSigmaEmbedding (w : Subword α) :
    Finset (Fin w.length) ≃ Σ u : Subword α, SubwordEmbedding u w where
  toFun S := ⟨w.extract S, w.extractEmb S⟩
  invFun p := p.2.img
  left_inv S := img_extractEmb w S
  right_inv := fun ⟨_, e⟩ ↦ by
    dsimp only; rw [← SubwordEmbedding.sigma_mk_castLeft (extract_img e) (w.extractEmb e.img),
      castLeft_extractEmb_img]

@[simp] lemma finsetEquivSigmaEmbedding_apply (w : Subword α) (S : Finset (Fin w.length)) :
    finsetEquivSigmaEmbedding w S = ⟨w.extract S, w.extractEmb S⟩ := rfl

@[simp] lemma finsetEquivSigmaEmbedding_symm_apply (w : Subword α)
    (p : Σ u : Subword α, SubwordEmbedding u w) : (finsetEquivSigmaEmbedding w).symm p = p.2.img :=
  rfl

end Subword

namespace SubwordEmbedding

variable {α : Type*}

/-- Canonical bijection between `SubwordEmbedding u w` and index subsets extracting $u$. -/
def equivFinsetSubtype (u w : Subword α) :
    SubwordEmbedding u w ≃ {S : Finset (Fin w.length) // w.extract S = u} where
  toFun e := ⟨e.img, Subword.extract_img e⟩
  invFun S := (w.extractEmb S.val).castLeft S.property
  left_inv e := Subword.castLeft_extractEmb_img e
  right_inv := fun ⟨_, hS⟩ ↦ by ext1; dsimp only; subst hS; simp

@[simp] lemma coe_equivFinsetSubtype_apply {u w : Subword α} (e : SubwordEmbedding u w) :
    ((equivFinsetSubtype u w e) : Finset (Fin w.length)) = e.img := rfl

@[simp] lemma equivFinsetSubtype_symm_apply (u w : Subword α)
    (S : {S : Finset (Fin w.length) // w.extract S = u}) :
    (equivFinsetSubtype u w).symm S = (w.extractEmb S.val).castLeft S.property := rfl

/-- Computable `Fintype` instance on `SubwordEmbedding u w` when $\alpha$ has decidable equality. -/
instance instFintype [DecidableEq α] (u w : Subword α) : Fintype (SubwordEmbedding u w) where
  elems := Finset.univ.map (equivFinsetSubtype u w).symm.toEmbedding
  complete e := Finset.mem_map.mpr
    ⟨equivFinsetSubtype u w e, Finset.mem_univ _, (equivFinsetSubtype u w).symm_apply_apply e⟩

end SubwordEmbedding

namespace Subword

variable {α : Type*}

/-- A word $u$ is a subword of $w$ ($u \le w$) iff `SubwordEmbedding u w` is nonempty. -/
lemma le_iff_nonempty_embedding {u w : Subword α} : u ≤ w ↔ Nonempty (SubwordEmbedding u w) :=
  le_iff.trans <| List.sublist_iff_exists_fin_orderEmbedding_get_eq.trans
    ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f, fun i ↦ (hf i).symm⟩⟩,
      fun ⟨e⟩ ↦ ⟨e.toOrderEmbedding, fun i ↦ (e.get_eq i).symm⟩⟩

lemma extract_le (w : Subword α) (S : Finset (Fin w.length)) : w.extract S ≤ w :=
  le_iff_nonempty_embedding.mpr ⟨w.extractEmb S⟩

/-- If `e : SubwordEmbedding u w` satisfies `e.img ⊆ S`, then `u ≤ w.extract S`. -/
lemma le_extract_of_img_subset {u w : Subword α} (e : SubwordEmbedding u w)
    {S : Finset (Fin w.length)} (hS : e.img ⊆ S) : u ≤ w.extract S := by
  rw [le_iff_nonempty_embedding]
  let T : Finset (Fin (w.extract S).length) :=
    Finset.univ.filter fun i ↦ w.extractEmb S i ∈ e.img
  have hmap : T.map (w.extractEmb S).toOrderEmbedding.toEmbedding = e.img := by
    ext j; simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi, fun hj ↦ ?_⟩
    have hjS : j ∈ (w.extractEmb S).img := by simpa using hS hj
    obtain ⟨i, rfl⟩ := SubwordEmbedding.mem_img.mp hjS; exact ⟨i, hj, rfl⟩
  have hTcard : T.card = u.length := by simpa using congrArg Finset.card hmap
  let g : Fin u.length ↪o Fin (w.extract S).length := T.orderEmbOfFin hTcard
  have hg : g.trans (w.extractEmb S).toOrderEmbedding = e.toOrderEmbedding := by
    rw [e.toOrderEmbedding_eq_orderEmbOfFin]
    refine Finset.orderEmbOfFin_unique' e.card_img fun i ↦ ?_
    rw [← hmap]; exact Finset.mem_map.mpr ⟨g i, Finset.orderEmbOfFin_mem T hTcard i, rfl⟩
  refine ⟨⟨g, fun i ↦ ?_⟩⟩
  have happ : w.extractEmb S (g i) = e i := congrArg (fun f : Fin u.length ↪o Fin w.length ↦ f i) hg
  exact ((w.extractEmb S).getElem_apply (g i)).symm.trans
    ((congrArg (fun k : Fin w.length ↦ w.ofSubword[k]) happ).trans (e.getElem_apply i))

/-- Subword extraction $S \mapsto w|_S$ is monotone with respect to subset inclusion. -/
lemma extract_mono (w : Subword α) : Monotone w.extract :=
  fun S₁ _ h ↦ le_extract_of_img_subset (w.extractEmb S₁) (by simpa using h)

end Subword

namespace SubwordEmbedding

variable {α : Type*} {u w : Subword α}

/-- A subword embedding $e$ is *normal* (Björner) if every consecutive equal-letter position
$j_2 = j_1 + 1$ with $w[j_1] = w[j_2]$ belongs to the image of $e$. -/
def IsNormal (e : SubwordEmbedding u w) : Prop :=
  ∀ j₁ j₂ : Fin w.length, (j₂ : ℕ) = (j₁ : ℕ) + 1 →
    w.ofSubword[j₁] = w.ofSubword[j₂] → ∃ i : Fin u.length, e i = j₂

@[simp, grind =] lemma isNormal_iff {e : SubwordEmbedding u w} :
    e.IsNormal ↔ ∀ j₁ j₂ : Fin w.length, (j₂ : ℕ) = (j₁ : ℕ) + 1 →
      w.ofSubword[j₁] = w.ofSubword[j₂] → ∃ i : Fin u.length, e i = j₂ := Iff.rfl

lemma isNormal_iff_mem_img (e : SubwordEmbedding u w) :
    e.IsNormal ↔ ∀ j₁ j₂ : Fin w.length, (j₂ : ℕ) = (j₁ : ℕ) + 1 →
      w.ofSubword[j₁] = w.ofSubword[j₂] → j₂ ∈ e.img := by simp [IsNormal]

lemma isNormal_refl (w : Subword α) : (SubwordEmbedding.refl w).IsNormal :=
  fun _ j₂ _ _ ↦ ⟨j₂, rfl⟩

end SubwordEmbedding

namespace Subword

variable {α : Type*}

/-- Repetition finset $R(w)$ of positions in $w$ equal to their immediate predecessor. -/
def repeatedPositions [DecidableEq α] (w : Subword α) : Finset (Fin w.length) :=
  Finset.univ.filter fun j₂ : Fin w.length ↦
    ∃ j₁ : Fin w.length, (j₂ : ℕ) = (j₁ : ℕ) + 1 ∧ w.ofSubword[j₁] = w.ofSubword[j₂]

lemma repeatedPositions_def [DecidableEq α] (w : Subword α) :
    w.repeatedPositions = Finset.univ.filter fun j₂ : Fin w.length ↦
      ∃ j₁ : Fin w.length, (j₂ : ℕ) = (j₁ : ℕ) + 1 ∧ w.ofSubword[j₁] = w.ofSubword[j₂] := rfl

@[simp, grind =] lemma mem_repeatedPositions [DecidableEq α] {w : Subword α} {j₂ : Fin w.length} :
    j₂ ∈ w.repeatedPositions ↔
      ∃ j₁ : Fin w.length, (j₂ : ℕ) = (j₁ : ℕ) + 1 ∧ w.ofSubword[j₁] = w.ofSubword[j₂] := by
  simp [repeatedPositions]

end Subword

namespace SubwordEmbedding

variable {α : Type*} {u w : Subword α}

/-- A subword embedding $e$ is normal if and only if $R(w) \subseteq \mathrm{Img}(e)$. -/
lemma isNormal_iff_repeatedPositions_subset_img [DecidableEq α] (e : SubwordEmbedding u w) :
    e.IsNormal ↔ w.repeatedPositions ⊆ e.img := by
  rw [e.isNormal_iff_mem_img, Finset.subset_iff]
  exact ⟨fun h _ hj₂ ↦ let ⟨j₁, hj, hw⟩ := Subword.mem_repeatedPositions.mp hj₂; h j₁ _ hj hw,
    fun h j₁ _ hj hw ↦ h (Subword.mem_repeatedPositions.mpr ⟨j₁, hj, hw⟩)⟩

/-- Computable decidability of `SubwordEmbedding.IsNormal` when $\alpha$ has decidable equality. -/
instance instDecidableIsNormal [DecidableEq α] (e : SubwordEmbedding u w) :
    Decidable e.IsNormal :=
  decidable_of_iff (w.repeatedPositions ⊆ e.img) e.isNormal_iff_repeatedPositions_subset_img.symm

/-- Equal-letter run characterization of normal embeddings: $e$ is normal iff for every constant
run $[a, b] \subseteq \mathrm{Fin}\,|w|$, every $k \in (a, b]$ belongs to $\mathrm{Img}(e)$. -/
lemma isNormal_iff_mem_img_of_const_Icc (e : SubwordEmbedding u w) :
    e.IsNormal ↔ ∀ a b : Fin w.length,
      (∀ k : Fin w.length, a ≤ k → k ≤ b → w.ofSubword[k] = w.ofSubword[a]) →
      ∀ k : Fin w.length, a < k → k ≤ b → k ∈ e.img := by
  rw [e.isNormal_iff_mem_img]
  refine ⟨fun h a b hconst k hak hkb ↦ ?_, fun h j₁ j₂ hj hw ↦ ?_⟩
  · have hk_pos : 1 ≤ (k : ℕ) := Nat.one_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hak)
    let j₁ : Fin w.length := ⟨(k : ℕ) - 1, by omega⟩
    have haj₁ : a ≤ j₁ := Fin.le_def.mpr (by have : (a : ℕ) < (k : ℕ) := hak; dsimp [j₁]; omega)
    have hj₁b : j₁ ≤ b := Fin.le_def.mpr (by have : (k : ℕ) ≤ (b : ℕ) := hkb; dsimp [j₁]; omega)
    exact h j₁ k (by dsimp [j₁]; omega) ((hconst j₁ haj₁ hj₁b).trans (hconst k hak.le hkb).symm)
  · refine h j₁ j₂ (fun k h₁ h₂ ↦ ?_) j₂ (Fin.lt_def.mpr (by omega)) le_rfl
    have : (j₁ : ℕ) ≤ (k : ℕ) := h₁; have : (k : ℕ) ≤ (j₂ : ℕ) := h₂
    rcases (by omega : (k : ℕ) = (j₁ : ℕ) ∨ (k : ℕ) = (j₂ : ℕ)) with hk | hk
    · rw [Fin.ext hk]
    · rw [Fin.ext hk, hw]

/-- If $w$ has no equal adjacent letters, then every subword embedding into $w$ is normal. -/
lemma isNormal_of_adjacent_ne (e : SubwordEmbedding u w)
    (hne : ∀ j₁ j₂ : Fin w.length, (j₂ : ℕ) = (j₁ : ℕ) + 1 → w.ofSubword[j₁] ≠ w.ofSubword[j₂]) :
    e.IsNormal := fun j₁ j₂ hj hw ↦ absurd hw (hne j₁ j₂ hj)

end SubwordEmbedding

namespace Subword

section Decidable

variable {α : Type*} [DecidableEq α]

/-- Finset $\mathcal{NE}(u, w)$ of normal subword embeddings from $u$ into $w$. -/
def normalEmbeddings (u w : Subword α) : Finset (SubwordEmbedding u w) :=
  Finset.univ.filter SubwordEmbedding.IsNormal

lemma normalEmbeddings_def (u w : Subword α) :
    normalEmbeddings u w = Finset.univ.filter SubwordEmbedding.IsNormal := rfl

@[simp, grind =] lemma mem_normalEmbeddings {u w : Subword α} {e : SubwordEmbedding u w} :
    e ∈ normalEmbeddings u w ↔ e.IsNormal := by simp [normalEmbeddings]

/-- Count $\mathrm{NE}(u, w) = |\mathcal{NE}(u, w)|$ of normal subword embeddings $u \to w$. -/
def normalEmbeddingCount (u w : Subword α) : ℕ := (normalEmbeddings u w).card

lemma normalEmbeddingCount_def (u w : Subword α) :
    normalEmbeddingCount u w = (normalEmbeddings u w).card := rfl

/-- If $u \not\le w$, then $\mathrm{NE}(u, w) = 0$. -/
lemma normalEmbeddingCount_eq_zero_of_not_le {u w : Subword α} (h : ¬ u ≤ w) :
    normalEmbeddingCount u w = 0 := by
  rw [normalEmbeddingCount, normalEmbeddings, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun e _ ↦ absurd (le_iff_nonempty_embedding.mpr ⟨e⟩) h

/-- Every word $w$ has a unique normal embedding into itself, namely `SubwordEmbedding.refl w`. -/
@[simp] lemma normalEmbeddingCount_self (w : Subword α) : normalEmbeddingCount w w = 1 := by
  rw [normalEmbeddingCount, Finset.card_eq_one]
  refine ⟨.refl w, ?_⟩; ext e; simp only [mem_normalEmbeddings, Finset.mem_singleton]
  refine ⟨fun _ ↦ SubwordEmbedding.img_injective ?_, fun he ↦ he ▸ SubwordEmbedding.isNormal_refl w⟩
  rw [SubwordEmbedding.img_refl]; exact Finset.eq_univ_of_card e.img (by simp)

/-- Subset-filter formula for $\mathrm{NE}(u, w)$ over index subsets $S \supseteq R(w)$. -/
lemma normalEmbeddingCount_eq_card_filter_finset (u w : Subword α) :
    normalEmbeddingCount u w = (Finset.univ.filter fun S : Finset (Fin w.length) ↦
      w.extract S = u ∧ w.repeatedPositions ⊆ S).card := by
  rw [normalEmbeddingCount]
  refine Finset.card_bij (fun e _ ↦ e.img) ?_ (fun _ _ _ _ h ↦ SubwordEmbedding.img_injective h) ?_
  · intro e he; simp [e.isNormal_iff_repeatedPositions_subset_img.mp (mem_normalEmbeddings.mp he)]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    let e : SubwordEmbedding u w := (w.extractEmb S).castLeft hS.1
    have himg : e.img = S := by rcases hS with ⟨rfl, _⟩; simp [e]
    exact ⟨e, mem_normalEmbeddings.mpr (e.isNormal_iff_repeatedPositions_subset_img.mpr
      (himg ▸ hS.2)), himg⟩

/-- For adjacent-distinct $w$, $\mathrm{NE}(u, w) = |\mathrm{SubwordEmbedding}\,u\,w|$. -/
lemma normalEmbeddingCount_eq_card_of_adjacent_ne (u w : Subword α)
    (hne : ∀ j₁ j₂ : Fin w.length, (j₂ : ℕ) = (j₁ : ℕ) + 1 → w.ofSubword[j₁] ≠ w.ofSubword[j₂]) :
    normalEmbeddingCount u w = Fintype.card (SubwordEmbedding u w) := by
  rw [normalEmbeddingCount, normalEmbeddings,
    Finset.filter_true_of_mem fun e _ ↦ e.isNormal_of_adjacent_ne hne]; rfl

/-- Finset $D(u, w, S) = \{k \in \mathrm{Fin}\,|w| \mid u \le w|_{S \setminus \{k\}}\}$ of
deletable positions. -/
def deletablePositions (u w : Subword α) (S : Finset (Fin w.length)) : Finset (Fin w.length) :=
  Finset.univ.filter fun k : Fin w.length ↦ u ≤ w.extract (S.erase k)

lemma deletablePositions_def (u w : Subword α) (S : Finset (Fin w.length)) :
    deletablePositions u w S =
      Finset.univ.filter fun k : Fin w.length ↦ u ≤ w.extract (S.erase k) := rfl

@[simp, grind =] lemma mem_deletablePositions {u w : Subword α} {S : Finset (Fin w.length)}
    {k : Fin w.length} : k ∈ deletablePositions u w S ↔ u ≤ w.extract (S.erase k) := by
  simp [deletablePositions]

/-- If $u < w$ and $u \le w|_S$, then the deletable position finset $D(u, w, S)$ is nonempty. -/
lemma deletablePositions_nonempty {u w : Subword α} (hlt : u < w)
    {S : Finset (Fin w.length)} (hS : u ≤ w.extract S) :
    (deletablePositions u w S).Nonempty := by
  obtain ⟨e₀⟩ := le_iff_nonempty_embedding.mp hS
  let e : SubwordEmbedding u w := e₀.trans (w.extractEmb S)
  have himg : e.img ⊆ S := by simpa using e₀.img_trans_subset (w.extractEmb S)
  have hex : ∃ k : Fin w.length, k ∉ e.img := by
    by_contra! hall
    have hcard := Finset.card_le_card (s := Finset.univ) fun x _ ↦ hall x
    simp only [Finset.card_univ, Fintype.card_fin, SubwordEmbedding.card_img] at hcard
    exact (length_lt_of_lt hlt).not_ge hcard
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, mem_deletablePositions.mpr
    (le_extract_of_img_subset e (Finset.subset_erase.mpr ⟨himg, hk⟩))⟩

/-- If $R(w) \subseteq S$, then $\min' D(u, w, S) \notin R(w)$. -/
lemma minDeletable_notMem_repeatedPositions {u w : Subword α} {S : Finset (Fin w.length)}
    (hrep : w.repeatedPositions ⊆ S) (hne : (deletablePositions u w S).Nonempty) :
    (deletablePositions u w S).min' hne ∉ w.repeatedPositions := by
  let k₀ : Fin w.length := (deletablePositions u w S).min' hne
  intro hk₀_rep
  obtain ⟨j₁, hj₁_eq, hw_eq⟩ := mem_repeatedPositions.mp hk₀_rep
  have hj₁_lt : j₁ < k₀ := Fin.lt_def.mpr (by omega)
  have hu_le : u ≤ w.extract (S.erase k₀) :=
    mem_deletablePositions.mp (Finset.min'_mem (deletablePositions u w S) hne)
  suffices hj₁_del : j₁ ∈ deletablePositions u w S by
    exact lt_irrefl k₀ (lt_of_le_of_lt (Finset.min'_le _ j₁ hj₁_del) hj₁_lt)
  rw [mem_deletablePositions]
  by_cases hj₁_S : j₁ ∈ S
  · refine hu_le.trans ?_
    let e₀ := w.extractEmb (S.erase k₀)
    let f : Fin (w.extract (S.erase k₀)).length → Fin w.length :=
      fun i ↦ if e₀ i = j₁ then k₀ else e₀ i
    have hf_strict : StrictMono f := fun a b hab ↦ by
      have heab : e₀ a < e₀ b := e₀.strictMono hab
      have ha_ne : e₀ a ≠ k₀ := (Finset.mem_erase.mp (by simpa [e₀] using e₀.apply_mem_img a)).1
      have hb_ne : e₀ b ≠ k₀ := (Finset.mem_erase.mp (by simpa [e₀] using e₀.apply_mem_img b)).1
      dsimp only [f]; split_ifs with ha hb hb
      · exact absurd (ha.trans hb.symm) (ne_of_lt heab)
      · rw [ha] at heab
        exact Fin.lt_def.mpr (by
          have : (j₁ : ℕ) < (e₀ b : ℕ) := heab; have := Fin.val_ne_of_ne hb_ne; omega)
      · rw [hb] at heab; exact heab.trans hj₁_lt
      · exact heab
    let e' : SubwordEmbedding (w.extract (S.erase k₀)) w :=
      ⟨OrderEmbedding.ofStrictMono f hf_strict, fun i ↦ by
        dsimp only [OrderEmbedding.coe_ofStrictMono, f]; split_ifs with hi
        · rw [← hw_eq, ← hi]; exact e₀.getElem_apply i
        · exact e₀.getElem_apply i⟩
    refine le_extract_of_img_subset e' fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := SubwordEmbedding.mem_img.mp hx
    have hi_S : e₀ i ∈ S := Finset.erase_subset k₀ S (by simpa [e₀] using e₀.apply_mem_img i)
    dsimp only [e', SubwordEmbedding.apply_mk, OrderEmbedding.coe_ofStrictMono, f]
    split_ifs with hi
    · exact Finset.mem_erase.mpr ⟨ne_of_gt hj₁_lt, hrep hk₀_rep⟩
    · exact Finset.mem_erase.mpr ⟨hi, hi_S⟩
  · exact hu_le.trans (w.extract_mono (by
      rw [Finset.erase_eq_of_notMem hj₁_S]; exact Finset.erase_subset k₀ S))

private lemma prefix_eq_of_lt_minDeletable {u w : Subword α} {S : Finset (Fin w.length)}
    (hS : u ≤ w.extract S) (hne : (deletablePositions u w S).Nonempty)
    {m : ℕ} (hm : m < ((deletablePositions u w S).min' hne : ℕ)) :
    ∃ hm_u : m < u.length,
      w.ofSubword[(⟨m, hm.trans ((deletablePositions u w S).min' hne).isLt⟩ : Fin w.length)] =
        u.ofSubword[(⟨m, hm_u⟩ : Fin u.length)] := by
  let k₀ := (deletablePositions u w S).min' hne
  obtain ⟨e₀⟩ := le_iff_nonempty_embedding.mp hS
  let e₁ : SubwordEmbedding u w := e₀.trans (w.extractEmb S)
  have himg₁ : e₁.img ⊆ S := by simpa using e₀.img_trans_subset (w.extractEmb S)
  have hall_mem : ∀ n (hn : n < (k₀ : ℕ)), ⟨n, hn.trans k₀.isLt⟩ ∈ e₁.img := fun n hn ↦ by
    by_contra hnot
    have hdel : (⟨n, hn.trans k₀.isLt⟩ : Fin w.length) ∈ deletablePositions u w S :=
      mem_deletablePositions.mpr
        (le_extract_of_img_subset e₁ (Finset.subset_erase.mpr ⟨himg₁, hnot⟩))
    exact Nat.not_lt.mpr (Finset.min'_le (deletablePositions u w S) _ hdel) hn
  have hstrong : ∀ n (hn : n < (k₀ : ℕ)),
      ∃ hn_u : n < u.length, e₁ ⟨n, hn_u⟩ = ⟨n, hn.trans k₀.isLt⟩ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; obtain ⟨t, ht⟩ := SubwordEmbedding.mem_img.mp (hall_mem n hn)
      have hid_le : ∀ x : Fin u.length, (x : ℕ) ≤ (e₁ x : ℕ) := by
        rintro ⟨xv, hxv⟩; induction xv with
        | zero => exact Nat.zero_le _
        | succ m ihm =>
          have he_lt : (e₁ ⟨m, Nat.lt_of_succ_lt hxv⟩ : ℕ) < (e₁ ⟨m + 1, hxv⟩ : ℕ) :=
            e₁.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self m))
          have := ihm (Nat.lt_of_succ_lt hxv); dsimp at *; omega
      have ht_le : (t : ℕ) ≤ n := by
        have := hid_le t; have hval : (e₁ t : ℕ) = n := congrArg Fin.val ht; omega
      rcases eq_or_lt_of_le ht_le with hteq | htlt
      · exact ⟨hteq ▸ t.isLt, by rw [show (⟨n, hteq ▸ t.isLt⟩ : Fin u.length) = t from
          Fin.ext hteq.symm, ht]⟩
      · obtain ⟨ht_u, hte₁⟩ := ih (t : ℕ) htlt (htlt.trans hn)
        rw [show (⟨(t : ℕ), ht_u⟩ : Fin u.length) = t from Fin.ext rfl, ht] at hte₁
        exact absurd (congrArg Fin.val hte₁) (by dsimp; omega)
  obtain ⟨hm_u, hme₁⟩ := hstrong m hm
  exact ⟨hm_u, (congrArg (fun k : Fin w.length ↦ w.ofSubword[k]) hme₁.symm).trans
    (e₁.getElem_apply ⟨m, hm_u⟩)⟩

private lemma minDeletable_insert_eq {u w : Subword α} {S : Finset (Fin w.length)}
    (hS : u ≤ w.extract S) (hrep : w.repeatedPositions ⊆ S)
    (hne : (deletablePositions u w S).Nonempty)
    (hk₀_notMem : (deletablePositions u w S).min' hne ∉ S)
    (hne' : (deletablePositions u w (insert ((deletablePositions u w S).min' hne) S)).Nonempty) :
    (deletablePositions u w (insert ((deletablePositions u w S).min' hne) S)).min' hne' =
      (deletablePositions u w S).min' hne := by
  let k₀ := (deletablePositions u w S).min' hne
  have hk₀_del' : k₀ ∈ deletablePositions u w (insert k₀ S) := by
    rw [mem_deletablePositions, Finset.erase_insert hk₀_notMem]; exact hS
  apply le_antisymm (Finset.min'_le _ k₀ hk₀_del')
  by_contra! hj_lt
  let j := (deletablePositions u w (insert k₀ S)).min' hne'
  have hj_del' : u ≤ w.extract ((insert k₀ S).erase j) :=
    mem_deletablePositions.mp (Finset.min'_mem _ hne')
  have hjk₀ : j ≠ k₀ := ne_of_lt hj_lt
  rw [show (insert k₀ S).erase j = insert k₀ (S.erase j) by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert]; grind] at hj_del'
  obtain ⟨e₀⟩ := le_iff_nonempty_embedding.mp hj_del'
  let e₂ : SubwordEmbedding u w := e₀.trans (w.extractEmb (insert k₀ (S.erase j)))
  have himg₂ : e₂.img ⊆ insert k₀ (S.erase j) := by
    simpa using e₀.img_trans_subset (w.extractEmb (insert k₀ (S.erase j)))
  have hk₀_in_e₂ : k₀ ∈ e₂.img := by
    by_contra hk₀_out
    have hsub : e₂.img ⊆ S.erase j := fun x hx ↦
      (Finset.mem_insert.mp (himg₂ hx)).resolve_left fun h ↦ hk₀_out (h ▸ hx)
    exact lt_irrefl k₀ (lt_of_le_of_lt
      (Finset.min'_le _ j (mem_deletablePositions.mpr (le_extract_of_img_subset e₂ hsub))) hj_lt)
  obtain ⟨q, hq⟩ := SubwordEmbedding.mem_img.mp hk₀_in_e₂
  have hj_not_e₂ : j ∉ e₂.img := fun hj_in ↦
    (Finset.mem_insert.mp (himg₂ hj_in)).elim hjk₀ fun hjS ↦ (Finset.mem_erase.mp hjS).1 rfl
  have hk₀_pos : 1 ≤ (k₀ : ℕ) := Nat.one_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hj_lt)
  have hq_le : (q : ℕ) ≤ (k₀ : ℕ) - 1 := by
    have hsub_Iio : (Finset.Iio q).map e₂.toOrderEmbedding.toEmbedding ⊆
        (Finset.Iio k₀).erase j := fun x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hx
      refine Finset.mem_erase.mpr ⟨fun htx ↦ hj_not_e₂ (htx ▸ e₂.apply_mem_img t), ?_⟩
      rw [Finset.mem_Iio, ← hq]; exact e₂.strictMono (Finset.mem_Iio.mp ht)
    have hcard := Finset.card_le_card hsub_Iio
    rwa [Finset.card_map, Fin.card_Iio,
      Finset.card_erase_of_mem (Finset.mem_Iio.mpr hj_lt), Fin.card_Iio] at hcard
  let km1 : Fin w.length := ⟨(k₀ : ℕ) - 1, by omega⟩
  have hkm1_lt : km1 < k₀ := Fin.lt_def.mpr (by dsimp [km1]; omega)
  have hk₀_lt_w : (k₀ : ℕ) < w.length := k₀.isLt
  rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
  · obtain ⟨hm_u, hw_km1⟩ := prefix_eq_of_lt_minDeletable hS hne hkm1_lt
    have hq_fin : (⟨(k₀ : ℕ) - 1, hm_u⟩ : Fin u.length) = q := Fin.ext hq_eq.symm
    have hw_k₀ : w.ofSubword[k₀] = u.ofSubword[q] :=
      (congrArg (fun k : Fin w.length ↦ w.ofSubword[k]) hq.symm).trans (e₂.getElem_apply q)
    have hw_adj : w.ofSubword[km1] = w.ofSubword[k₀] :=
      hw_km1.trans ((congrArg (fun k : Fin u.length ↦ u.ofSubword[k]) hq_fin).trans hw_k₀.symm)
    exact minDeletable_notMem_repeatedPositions hrep hne
      (mem_repeatedPositions.mpr ⟨km1, by dsimp [km1]; omega, hw_adj⟩)
  · have hf_strict : StrictMono (fun t : Fin u.length ↦
        if _ : (t : ℕ) ≤ (q : ℕ) then (⟨(t : ℕ), by omega⟩ : Fin w.length) else e₂ t) := by
      intro a b hab; dsimp only; split_ifs with ha hb hb
      · exact Fin.lt_def.mpr hab
      · have hk₀_lt_eb : k₀ < e₂ b := hq ▸ e₂.strictMono (Fin.lt_def.mpr (by omega))
        exact Fin.lt_def.mpr (by have : (k₀ : ℕ) < (e₂ b : ℕ) := hk₀_lt_eb; dsimp at *; omega)
      · exact absurd (le_trans (le_of_lt hab) hb) (not_le.mpr (Nat.lt_of_not_ge ha))
      · exact e₂.strictMono hab
    let e_hyb : SubwordEmbedding u w :=
      ⟨OrderEmbedding.ofStrictMono _ hf_strict, fun t ↦ by
        dsimp only [OrderEmbedding.coe_ofStrictMono]; split_ifs with ht
        · obtain ⟨_, hwt⟩ := prefix_eq_of_lt_minDeletable hS hne (by omega : (t : ℕ) < (k₀ : ℕ))
          exact hwt.trans (congrArg (fun k : Fin u.length ↦ u.ofSubword[k]) (Fin.ext rfl))
        · exact e₂.getElem_apply t⟩
    have hhyb_sub : e_hyb.img ⊆ S.erase km1 := fun x hx ↦ by
      obtain ⟨t, rfl⟩ := SubwordEmbedding.mem_img.mp hx
      dsimp only [e_hyb, SubwordEmbedding.apply_mk, OrderEmbedding.coe_ofStrictMono]
      split_ifs with ht
      · let xt : Fin w.length := ⟨(t : ℕ), by omega⟩
        have hxt_lt : xt < k₀ := Fin.lt_def.mpr (by dsimp [xt]; omega)
        have hxt_S : xt ∈ S := by
          by_contra hxt_notS
          have hxt_del : xt ∈ deletablePositions u w S := by
            rw [mem_deletablePositions, Finset.erase_eq_of_notMem hxt_notS]; exact hS
          exact lt_irrefl k₀ (lt_of_le_of_lt (Finset.min'_le _ xt hxt_del) hxt_lt)
        exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [xt, km1]; omega), hxt_S⟩
      · have hk₀_lt : k₀ < e₂ t := hq ▸ e₂.strictMono (Fin.lt_def.mpr (by omega))
        rcases Finset.mem_insert.mp (himg₂ (e₂.apply_mem_img t)) with heq_k₀ | he₂_S
        · exact absurd heq_k₀ (ne_of_gt hk₀_lt)
        · exact Finset.mem_erase.mpr
            ⟨ne_of_gt (hkm1_lt.trans hk₀_lt), Finset.erase_subset j S he₂_S⟩
    exact lt_irrefl k₀ (lt_of_le_of_lt
      (Finset.min'_le _ km1 (mem_deletablePositions.mpr (le_extract_of_img_subset e_hyb hhyb_sub)))
      hkm1_lt)

/-- Sign-reversing involution cancellation: for $u < w$, the alternating sum of $(-1)^{|w| - |S|}$
over all index subsets $S \subseteq \mathrm{Fin}\,|w|$ with $u \le w|_S$ and $R(w) \subseteq S$
vanishes. -/
lemma sum_sign_normalFilter_eq_zero_of_lt {u w : Subword α} (hlt : u < w) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin w.length) ↦
        u ≤ w.extract S ∧ w.repeatedPositions ⊆ S),
      (-1 : ℤ) ^ (w.length - S.card) = 0 := by
  let F := Finset.univ.filter fun S : Finset (Fin w.length) ↦
    u ≤ w.extract S ∧ w.repeatedPositions ⊆ S
  let g : ∀ S ∈ F, Finset (Fin w.length) := fun S hS ↦
    let hne := deletablePositions_nonempty hlt (Finset.mem_filter.mp hS).2.1
    let k₀ := (deletablePositions u w S).min' hne
    if k₀ ∈ S then S.erase k₀ else insert k₀ S
  have hg_mem : ∀ S (hS : S ∈ F), g S hS ∈ F := fun S hS ↦ by
    obtain ⟨_, huS, hrepS⟩ := Finset.mem_filter.mp hS
    let hne := deletablePositions_nonempty hlt huS
    let k₀ := (deletablePositions u w S).min' hne
    dsimp only [F, g]; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> split_ifs with hk₀S
    · exact mem_deletablePositions.mp (Finset.min'_mem _ hne)
    · exact huS.trans (w.extract_mono (Finset.subset_insert k₀ S))
    · exact Finset.subset_erase.mpr ⟨hrepS, minDeletable_notMem_repeatedPositions hrepS hne⟩
    · exact hrepS.trans (Finset.subset_insert k₀ S)
  refine Finset.sum_involution g ?_ ?_ hg_mem ?_
  · intro S hS
    obtain ⟨_, huS, _⟩ := Finset.mem_filter.mp hS
    let hne := deletablePositions_nonempty hlt huS
    let k₀ := (deletablePositions u w S).min' hne
    have hcard_le : S.card ≤ w.length := by simpa using Finset.card_le_univ S
    dsimp only [g]; split_ifs with hk₀S
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨k₀, hk₀S⟩
      rw [show w.length - (S.erase k₀).card = (w.length - S.card) + 1 by
        rw [Finset.card_erase_of_mem hk₀S]; omega, pow_succ, mul_neg_one, add_neg_cancel]
    · have hlt_w : S.card < w.length := by
        by_contra! hge
        have heq_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simp; omega)
        have hk₀_univ : k₀ ∈ (Finset.univ : Finset (Fin w.length)) := Finset.mem_univ k₀
        rw [← heq_univ] at hk₀_univ; exact hk₀S hk₀_univ
      rw [show w.length - S.card = (w.length - (insert k₀ S).card) + 1 by
        rw [Finset.card_insert_of_notMem hk₀S]; omega, pow_succ, mul_neg_one, neg_add_cancel]
  · intro S hS _; dsimp only [g]
    let hne := deletablePositions_nonempty hlt (Finset.mem_filter.mp hS).2.1
    let k₀ := (deletablePositions u w S).min' hne
    split_ifs with hk₀S <;> intro heq
    · have hk₀_mem : k₀ ∈ S := hk₀S; rw [← heq] at hk₀_mem; exact Finset.notMem_erase k₀ S hk₀_mem
    · have hmem : k₀ ∈ insert k₀ S := Finset.mem_insert_self k₀ S; rw [heq] at hmem; exact hk₀S hmem
  · intro S hS
    obtain ⟨_, huS, hrepS⟩ := Finset.mem_filter.mp hS
    let hne := deletablePositions_nonempty hlt huS
    let k₀ := (deletablePositions u w S).min' hne
    have hmin_eq : ∀ (hne' : (deletablePositions u w (g S hS)).Nonempty),
        (deletablePositions u w (g S hS)).min' hne' = k₀ := fun hne' ↦ by
      dsimp only [g] at hne' ⊢; split_ifs at hne' ⊢ with hk₀S
      · have hk₀_del' : k₀ ∈ deletablePositions u w (S.erase k₀) := by
          rw [mem_deletablePositions, Finset.erase_idem]
          exact mem_deletablePositions.mp (Finset.min'_mem _ hne)
        refine le_antisymm (Finset.min'_le _ k₀ hk₀_del') (Finset.min'_le _ _ ?_)
        have hx := Finset.min'_mem _ hne'
        rw [mem_deletablePositions] at hx ⊢
        exact hx.trans (w.extract_mono fun y hy ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hy).1, Finset.erase_subset k₀ S (Finset.erase_subset _ _ hy)⟩)
      · exact minDeletable_insert_eq huS hrepS hne hk₀S hne'
    have hinv : ∀ (T : Finset (Fin w.length)) (hneT : (deletablePositions u w T).Nonempty),
        T = g S hS →
        (if (deletablePositions u w T).min' hneT ∈ T then
          T.erase ((deletablePositions u w T).min' hneT)
        else insert ((deletablePositions u w T).min' hneT) T) = S := by
      rintro _ hneT rfl; rw [hmin_eq hneT]; dsimp only [g]
      split_ifs with hk₀S h1 h2
      · exact absurd h1 (Finset.notMem_erase k₀ S)
      · exact Finset.insert_erase hk₀S
      · exact Finset.erase_insert hk₀S
      · exact absurd (Finset.mem_insert_self k₀ S) h2
    exact hinv (g S hS) _ rfl

/-- Interval convolution identity $\sum_{x \in [u, w]} (-1)^{|w| - |x|} \mathrm{NE}(x, w) =
\delta_{u, w}$ over any ring $R$. -/
lemma sum_Icc_neg_one_pow_mul_normalEmbeddingCount {R : Type*} [Ring R] (u w : Subword α) :
    ∑ x ∈ Finset.Icc u w, (-1 : R) ^ (w.length - x.length) * (normalEmbeddingCount x w : R) =
      if u = w then 1 else 0 := by
  suffices hint : ∑ x ∈ Finset.Icc u w,
      (-1 : ℤ) ^ (w.length - x.length) * (normalEmbeddingCount x w : ℤ) =
        if u = w then 1 else 0 by
    simpa [map_sum] using congrArg (Int.castRingHom R) hint
  split_ifs with huw
  · subst huw; simp
  · by_cases hle : u ≤ w
    · have hlt : u < w := lt_of_le_of_ne hle huw
      let F := Finset.univ.filter fun S : Finset (Fin w.length) ↦
        u ≤ w.extract S ∧ w.repeatedPositions ⊆ S
      have hfib : (∑ S ∈ F, (-1 : ℤ) ^ (w.length - S.card)) =
          ∑ x ∈ Finset.Icc u w,
            (-1 : ℤ) ^ (w.length - x.length) * (normalEmbeddingCount x w : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := w.extract) (t := Finset.Icc u w)]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hux : u ≤ x := (Finset.mem_Icc.mp hx).1
          have hfilter_eq : F.filter (fun S ↦ w.extract S = x) = Finset.univ.filter
              (fun S : Finset (Fin w.length) ↦ w.extract S = x ∧ w.repeatedPositions ⊆ S) := by
            ext S; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨_, hr⟩, hSx⟩ ↦ ⟨hSx, hr⟩, fun ⟨hSx, hr⟩ ↦ ⟨⟨hSx ▸ hux, hr⟩, hSx⟩⟩
          rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ) ^ (w.length - x.length))
              (fun S hS ↦ by rw [← (Finset.mem_filter.mp hS).2, length_extract]),
            Finset.sum_const, hfilter_eq, ← normalEmbeddingCount_eq_card_filter_finset,
            nsmul_eq_mul, mul_comm]
        · exact fun S hS ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2.1, w.extract_le S⟩
      rw [← hfib]; exact sum_sign_normalFilter_eq_zero_of_lt hlt
    · exact Finset.sum_eq_zero fun x hx ↦
        absurd ((Finset.mem_Icc.mp hx).1.trans (Finset.mem_Icc.mp hx).2) hle

/-- **Björner's Subword Möbius Formula**: $\mu_R(u, w) = (-1)^{|w| - |u|} \mathrm{NE}(u, w)$ over
any ring $R$ and alphabet $\alpha$ with decidable equality. -/
theorem mu_eq_neg_one_pow_mul_normalEmbeddingCount {R : Type*} [Ring R] (u w : Subword α) :
    IncidenceAlgebra.mu R u w =
      (-1 : R) ^ (w.length - u.length) * (normalEmbeddingCount u w : R) := by
  let bmu : IncidenceAlgebra R (Subword α) :=
    ⟨fun x y ↦ (-1 : R) ^ (y.length - x.length) * (normalEmbeddingCount x y : R),
      fun _ _ hxy ↦ by simp [normalEmbeddingCount_eq_zero_of_not_le hxy]⟩
  have hzeta : (IncidenceAlgebra.zeta R * bmu : IncidenceAlgebra R (Subword α)) = 1 := by
    ext x y
    calc (IncidenceAlgebra.zeta R * bmu : IncidenceAlgebra R (Subword α)) x y
        = ∑ z ∈ Finset.Icc x y, (if x ≤ z then (1 : R) else 0) * bmu z y := by
          rw [IncidenceAlgebra.mul_apply]; rfl
      _ = ∑ z ∈ Finset.Icc x y,
            (-1 : R) ^ (y.length - z.length) * (normalEmbeddingCount z y : R) :=
          Finset.sum_congr rfl fun z hz ↦ by simp [(Finset.mem_Icc.mp hz).1, bmu]
      _ = if x = y then 1 else 0 := sum_Icc_neg_one_pow_mul_normalEmbeddingCount x y
      _ = (1 : IncidenceAlgebra R (Subword α)) x y := (IncidenceAlgebra.one_apply x y).symm
  exact congrArg (fun f : IncidenceAlgebra R (Subword α) ↦ f u w)
    (left_inv_eq_right_inv (IncidenceAlgebra.mu_mul_zeta R (Subword α)) hzeta)

/-- Over $\mathbb{Z}$, $|\mu_{\mathbb{Z}}(u, w)| = \mathrm{NE}(u, w)$. -/
lemma natAbs_mu_int_eq_normalEmbeddingCount (u w : Subword α) :
    (IncidenceAlgebra.mu ℤ u w).natAbs = normalEmbeddingCount u w := by
  rw [mu_eq_neg_one_pow_mul_normalEmbeddingCount, Int.natAbs_mul, Int.natAbs_pow]; simp

end Decidable

/-- Over $\mathrm{Fin}\,2$, the subword $01$ has $4$ embeddings into $0011$. -/
lemma card_embedding_zeroOne_zeroZeroOneOne :
    Fintype.card (SubwordEmbedding (toSubword ([0, 1] : List (Fin 2)))
      (toSubword [0, 0, 1, 1])) = 4 := by
  rw [Fintype.card_congr (SubwordEmbedding.equivFinsetSubtype _ _), Fintype.card_subtype]
  simp only [extract_eq_filter_finRange, toSubword_inj]; decide

/-- Over $\mathrm{Fin}\,2$, the subword $01$ has $1$ normal embedding into $0011$. -/
lemma normalEmbeddingCount_zeroOne_zeroZeroOneOne :
    normalEmbeddingCount (toSubword ([0, 1] : List (Fin 2))) (toSubword [0, 0, 1, 1]) = 1 := by
  rw [normalEmbeddingCount_eq_card_filter_finset]
  simp only [extract_eq_filter_finRange, toSubword_inj]; decide

/-- Normal embeddings form a strict subset of all subword embeddings for $u = 01$ and $w = 0011$. -/
lemma normalEmbeddingCount_lt_card_zeroOne_zeroZeroOneOne :
    normalEmbeddingCount (toSubword ([0, 1] : List (Fin 2))) (toSubword [0, 0, 1, 1]) <
      Fintype.card (SubwordEmbedding (toSubword ([0, 1] : List (Fin 2)))
        (toSubword [0, 0, 1, 1])) := by
  rw [normalEmbeddingCount_zeroOne_zeroZeroOneOne, card_embedding_zeroOne_zeroZeroOneOne]; decide

/-- Positive witness for `SubwordEmbedding.IsNormal` on distinct multi-letter binary words. -/
lemma exists_isNormal_zeroOne_zeroZeroOneOne :
    ∃ e : SubwordEmbedding (toSubword ([0, 1] : List (Fin 2))) (toSubword [0, 0, 1, 1]),
      e.IsNormal := by
  have hpos : 0 < (normalEmbeddings (toSubword ([0, 1] : List (Fin 2)))
      (toSubword [0, 0, 1, 1])).card := by
    rw [← normalEmbeddingCount, normalEmbeddingCount_zeroOne_zeroZeroOneOne]; exact Nat.zero_lt_one
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos; exact ⟨e, mem_normalEmbeddings.mp he⟩

/-- Negative witness for `SubwordEmbedding.IsNormal` on distinct multi-letter binary words. -/
lemma exists_not_isNormal_zeroOne_zeroZeroOneOne :
    ∃ e : SubwordEmbedding (toSubword ([0, 1] : List (Fin 2))) (toSubword [0, 0, 1, 1]),
      ¬ e.IsNormal := by
  have hlt := normalEmbeddingCount_lt_card_zeroOne_zeroZeroOneOne
  rw [normalEmbeddingCount, ← Finset.card_univ] at hlt
  obtain ⟨e, _, he_not⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_univ_iff.mpr fun heq ↦ lt_irrefl _ (heq ▸ hlt))
  exact ⟨e, fun hnorm ↦ he_not (mem_normalEmbeddings.mpr hnorm)⟩

/-- In the binary subword poset, $\mu_{\mathbb{Z}}(01, 0011) = 1$. -/
lemma mu_int_zeroOne_zeroZeroOneOne :
    IncidenceAlgebra.mu ℤ (toSubword ([0, 1] : List (Fin 2))) (toSubword [0, 0, 1, 1]) = 1 := by
  rw [mu_eq_neg_one_pow_mul_normalEmbeddingCount, normalEmbeddingCount_zeroOne_zeroZeroOneOne]
  decide

/-- Non-vanishing Möbius value witness $\mu_{\mathbb{Z}}(01, 0011) \ne 0$. -/
lemma mu_int_zeroOne_zeroZeroOneOne_ne_zero :
    IncidenceAlgebra.mu ℤ (toSubword ([0, 1] : List (Fin 2))) (toSubword [0, 0, 1, 1]) ≠ 0 := by
  rw [mu_int_zeroOne_zeroZeroOneOne]; exact one_ne_zero

private lemma mu_int_toSubword_eq (u w : List (Fin 2)) :
    IncidenceAlgebra.mu ℤ (toSubword u) (toSubword w) = (-1 : ℤ) ^ (w.length - u.length) *
      ((Finset.univ.filter fun S : Finset (Fin (toSubword w).length) ↦
        ((List.finRange (toSubword w).length).filter (· ∈ S)).map
          (fun j ↦ (toSubword w).ofSubword[j]) = u ∧
            (toSubword w).repeatedPositions ⊆ S).card : ℤ) := by
  rw [mu_eq_neg_one_pow_mul_normalEmbeddingCount, normalEmbeddingCount_eq_card_filter_finset]
  simp only [extract_eq_filter_finRange, toSubword_inj]
  rfl

/-- In the binary subword poset, $\mu_{\mathbb{Z}}(0, 0101) = -2$. -/
lemma mu_int_zero_zeroOneZeroOne :
    IncidenceAlgebra.mu ℤ (toSubword ([0] : List (Fin 2))) (toSubword [0, 1, 0, 1]) = -2 := by
  rw [mu_int_toSubword_eq]; decide

/-- In the binary subword poset, $\mu_{\mathbb{Z}}(01, 0101) = 3$. -/
lemma mu_int_zeroOne_zeroOneZeroOne :
    IncidenceAlgebra.mu ℤ (toSubword ([0, 1] : List (Fin 2))) (toSubword [0, 1, 0, 1]) = 3 := by
  rw [mu_int_toSubword_eq]; decide

/-- In the binary subword poset, $\mu_{\mathbb{Z}}(0, 110) = 0$ even though $0 \le 110$. -/
lemma mu_int_zero_oneOneZero :
    IncidenceAlgebra.mu ℤ (toSubword ([0] : List (Fin 2))) (toSubword [1, 1, 0]) = 0 := by
  rw [mu_int_toSubword_eq]; decide

end Subword
