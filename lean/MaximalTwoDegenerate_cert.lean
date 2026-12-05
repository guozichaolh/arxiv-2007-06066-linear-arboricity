/-!
# Maximal 2-Degenerate Delta <= 4 Minimal 10-State / 76-Transition Certificate

Pure Lean 4 core certificate (zero external imports) generated
from data/max2deg_cert.json and kernel-checked via decide.
-/

namespace Arxiv200706066MaxCert

inductive Shape where
  | s33 : Shape
  | s222 : Shape
  | s1122 : Shape
  | s11112 : Shape
  deriving DecidableEq

def allShapes : List Shape := [.s33, .s222, .s1122, .s11112]

def shapeList : Shape → List Nat
  | .s33 => [3, 3]
  | .s222 => [2, 2, 2]
  | .s1122 => [1, 1, 2, 2]
  | .s11112 => [1, 1, 1, 1, 2]

structure PState where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  deriving DecidableEq

def nodeShape (i : Fin 10) : Shape :=
  match i.val with
  | 0 => .s33
  | 1 => .s222
  | 2 => .s1122
  | 3 => .s1122
  | 4 => .s11112
  | 5 => .s11112
  | 6 => .s11112
  | 7 => .s11112
  | 8 => .s11112
  | _ => .s11112

def nodeStates (i : Fin 10) : List PState :=
  match i.val with
  | 0 => [
      ⟨0, 1, 0, 0, 1, 1⟩
    ]
  | 1 => [
      ⟨0, 1, 0, 1, 2, 2⟩, ⟨0, 2, 0, 2, 1, 1⟩, ⟨1, 2, 0, 0, 1, 2⟩
    ]
  | 2 => [
      ⟨0, 2, 1, 2, 3, 3⟩, ⟨0, 3, 1, 3, 2, 2⟩, ⟨1, 2, 0, 2, 3, 3⟩, ⟨1, 3, 0, 3, 2, 2⟩,
      ⟨2, 3, 0, 1, 2, 3⟩, ⟨2, 3, 0, 2, 1, 3⟩
    ]
  | 3 => [
      ⟨0, 2, 1, 2, 3, 3⟩, ⟨0, 3, 1, 3, 2, 2⟩, ⟨1, 2, 0, 2, 3, 3⟩, ⟨1, 3, 0, 3, 2, 2⟩,
      ⟨2, 3, 0, 2, 1, 3⟩, ⟨2, 3, 0, 3, 1, 2⟩
    ]
  | 4 => [
      ⟨0, 1, 2, 3, 4, 4⟩, ⟨0, 2, 1, 3, 4, 4⟩, ⟨0, 3, 1, 2, 4, 4⟩, ⟨0, 4, 1, 2, 3, 4⟩,
      ⟨0, 4, 1, 4, 2, 3⟩, ⟨1, 2, 0, 3, 4, 4⟩, ⟨1, 4, 0, 2, 3, 4⟩, ⟨1, 4, 0, 4, 2, 3⟩,
      ⟨2, 3, 0, 1, 4, 4⟩, ⟨2, 4, 0, 1, 3, 4⟩, ⟨2, 4, 0, 3, 1, 4⟩, ⟨3, 4, 0, 1, 2, 4⟩,
      ⟨3, 4, 0, 2, 1, 4⟩
    ]
  | 5 => [
      ⟨0, 1, 2, 3, 4, 4⟩, ⟨0, 2, 1, 3, 4, 4⟩, ⟨0, 3, 1, 2, 4, 4⟩, ⟨0, 4, 1, 3, 2, 4⟩,
      ⟨0, 4, 1, 4, 2, 3⟩, ⟨1, 3, 0, 2, 4, 4⟩, ⟨1, 4, 0, 2, 3, 4⟩, ⟨1, 4, 0, 4, 2, 3⟩,
      ⟨2, 3, 0, 1, 4, 4⟩, ⟨2, 4, 0, 1, 3, 4⟩, ⟨2, 4, 0, 4, 1, 3⟩, ⟨3, 4, 0, 1, 2, 4⟩,
      ⟨3, 4, 0, 2, 1, 4⟩
    ]
  | 6 => [
      ⟨0, 1, 2, 3, 4, 4⟩, ⟨0, 2, 1, 3, 4, 4⟩, ⟨0, 3, 1, 2, 4, 4⟩, ⟨0, 4, 1, 2, 3, 4⟩,
      ⟨0, 4, 1, 3, 2, 4⟩, ⟨1, 2, 0, 3, 4, 4⟩, ⟨1, 3, 0, 2, 4, 4⟩, ⟨1, 4, 0, 2, 3, 4⟩,
      ⟨1, 4, 0, 3, 2, 4⟩, ⟨2, 3, 0, 1, 4, 4⟩, ⟨2, 4, 0, 1, 3, 4⟩, ⟨2, 4, 0, 3, 1, 4⟩,
      ⟨3, 4, 0, 1, 2, 4⟩, ⟨3, 4, 0, 2, 1, 4⟩
    ]
  | 7 => [
      ⟨0, 1, 2, 3, 4, 4⟩, ⟨0, 2, 1, 3, 4, 4⟩, ⟨0, 4, 1, 2, 3, 4⟩, ⟨0, 4, 1, 3, 2, 4⟩,
      ⟨0, 4, 1, 4, 2, 3⟩, ⟨1, 2, 0, 3, 4, 4⟩, ⟨1, 3, 0, 2, 4, 4⟩, ⟨1, 4, 0, 2, 3, 4⟩,
      ⟨1, 4, 0, 3, 2, 4⟩, ⟨2, 3, 0, 1, 4, 4⟩, ⟨2, 4, 0, 1, 3, 4⟩, ⟨2, 4, 0, 3, 1, 4⟩,
      ⟨3, 4, 0, 1, 2, 4⟩, ⟨3, 4, 0, 2, 1, 4⟩
    ]
  | 8 => [
      ⟨0, 1, 2, 3, 4, 4⟩, ⟨0, 2, 1, 3, 4, 4⟩, ⟨0, 3, 1, 2, 4, 4⟩, ⟨0, 4, 1, 3, 2, 4⟩,
      ⟨0, 4, 1, 4, 2, 3⟩, ⟨1, 2, 0, 3, 4, 4⟩, ⟨1, 3, 0, 2, 4, 4⟩, ⟨1, 4, 0, 2, 3, 4⟩,
      ⟨1, 4, 0, 4, 2, 3⟩, ⟨2, 3, 0, 1, 4, 4⟩, ⟨2, 4, 0, 1, 3, 4⟩, ⟨2, 4, 0, 3, 1, 4⟩,
      ⟨3, 4, 0, 1, 2, 4⟩, ⟨3, 4, 0, 2, 1, 4⟩
    ]
  | _ => [
      ⟨0, 1, 2, 3, 4, 4⟩, ⟨0, 2, 1, 3, 4, 4⟩, ⟨0, 3, 1, 2, 4, 4⟩, ⟨0, 4, 1, 2, 3, 4⟩,
      ⟨0, 4, 1, 3, 2, 4⟩, ⟨0, 4, 1, 4, 2, 3⟩, ⟨1, 2, 0, 3, 4, 4⟩, ⟨1, 3, 0, 2, 4, 4⟩,
      ⟨1, 4, 0, 2, 3, 4⟩, ⟨1, 4, 0, 4, 2, 3⟩, ⟨2, 4, 0, 1, 3, 4⟩, ⟨2, 4, 0, 4, 1, 3⟩,
      ⟨3, 4, 0, 1, 2, 4⟩, ⟨3, 4, 0, 2, 1, 4⟩
    ]

def transEntry (i : Fin 10) (u w : Nat) : Option (Fin 10 × List Nat) :=
  match i.val, u, w with
  | 0, 0, 1 => some (⟨1, by decide⟩, [0, 1, 2])
  | 1, 0, 1 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 1, 0, 2 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 1, 1, 2 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 2, 0, 1 => some (⟨1, by decide⟩, [0, 1, 2])
  | 2, 0, 2 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 2, 0, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 2, 1, 2 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 2, 1, 3 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 2, 2, 3 => some (⟨4, by decide⟩, [0, 2, 1, 3, 4])
  | 3, 0, 1 => some (⟨1, by decide⟩, [0, 1, 2])
  | 3, 0, 2 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 3, 0, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 3, 1, 2 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 3, 1, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 3, 2, 3 => some (⟨5, by decide⟩, [0, 2, 3, 1, 4])
  | 4, 0, 1 => some (⟨2, by decide⟩, [0, 1, 3, 2])
  | 4, 0, 2 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 4, 0, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 4, 0, 4 => some (⟨5, by decide⟩, [0, 1, 3, 2, 4])
  | 4, 1, 2 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 4, 1, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 4, 1, 4 => some (⟨4, by decide⟩, [1, 0, 2, 3, 4])
  | 4, 2, 3 => some (⟨2, by decide⟩, [0, 1, 3, 2])
  | 4, 2, 4 => some (⟨5, by decide⟩, [1, 0, 3, 2, 4])
  | 4, 3, 4 => some (⟨4, by decide⟩, [0, 2, 1, 3, 4])
  | 5, 0, 1 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 5, 0, 2 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 5, 0, 3 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 5, 0, 4 => some (⟨7, by decide⟩, [2, 0, 1, 3, 4])
  | 5, 1, 2 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 5, 1, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 5, 1, 4 => some (⟨6, by decide⟩, [1, 3, 0, 2, 4])
  | 5, 2, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 5, 2, 4 => some (⟨6, by decide⟩, [1, 3, 0, 2, 4])
  | 5, 3, 4 => some (⟨7, by decide⟩, [0, 1, 2, 3, 4])
  | 6, 0, 1 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 6, 0, 2 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 6, 0, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 6, 0, 4 => some (⟨4, by decide⟩, [0, 1, 2, 3, 4])
  | 6, 1, 2 => some (⟨2, by decide⟩, [0, 1, 3, 2])
  | 6, 1, 3 => some (⟨2, by decide⟩, [0, 1, 3, 2])
  | 6, 1, 4 => some (⟨5, by decide⟩, [0, 1, 2, 3, 4])
  | 6, 2, 3 => some (⟨2, by decide⟩, [0, 1, 3, 2])
  | 6, 2, 4 => some (⟨8, by decide⟩, [2, 3, 0, 1, 4])
  | 6, 3, 4 => some (⟨8, by decide⟩, [2, 3, 0, 1, 4])
  | 7, 0, 1 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 7, 0, 2 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 7, 0, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 7, 0, 4 => some (⟨4, by decide⟩, [0, 2, 3, 1, 4])
  | 7, 1, 2 => some (⟨2, by decide⟩, [0, 1, 3, 2])
  | 7, 1, 3 => some (⟨2, by decide⟩, [0, 1, 3, 2])
  | 7, 1, 4 => some (⟨9, by decide⟩, [0, 2, 1, 3, 4])
  | 7, 2, 3 => some (⟨2, by decide⟩, [0, 1, 3, 2])
  | 7, 2, 4 => some (⟨9, by decide⟩, [0, 2, 1, 3, 4])
  | 7, 3, 4 => some (⟨5, by decide⟩, [0, 1, 2, 3, 4])
  | 8, 0, 1 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 8, 0, 2 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 8, 0, 3 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 8, 0, 4 => some (⟨4, by decide⟩, [0, 3, 2, 1, 4])
  | 8, 1, 2 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 8, 1, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 8, 1, 4 => some (⟨6, by decide⟩, [1, 2, 0, 3, 4])
  | 8, 2, 3 => some (⟨2, by decide⟩, [0, 1, 3, 2])
  | 8, 2, 4 => some (⟨4, by decide⟩, [0, 2, 1, 3, 4])
  | 8, 3, 4 => some (⟨4, by decide⟩, [0, 2, 1, 3, 4])
  | 9, 0, 1 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 9, 0, 2 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 9, 0, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 9, 0, 4 => some (⟨4, by decide⟩, [1, 0, 2, 3, 4])
  | 9, 1, 2 => some (⟨3, by decide⟩, [0, 1, 2, 3])
  | 9, 1, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 9, 1, 4 => some (⟨4, by decide⟩, [1, 0, 2, 3, 4])
  | 9, 2, 3 => some (⟨2, by decide⟩, [0, 1, 2, 3])
  | 9, 2, 4 => some (⟨4, by decide⟩, [1, 0, 2, 3, 4])
  | 9, 3, 4 => some (⟨6, by decide⟩, [0, 1, 2, 3, 4])
  | _, _, _ => none

def getNthD : List Nat → Nat → Nat → Nat
  | [], _, defVal => defVal
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, defVal => getNthD xs n defVal

def lePair : Nat × Nat → Nat × Nat → Bool
  | (d1, i1), (d2, i2) => d1 < d2 || (d1 == d2 && i1 ≤ i2)

def insertItem : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
  | x, [] => [x]
  | x, y :: ys => if lePair x y then x :: y :: ys else y :: insertItem x ys

def sortItems : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertItem x (sortItems xs)

def remDef (sh : Shape) (u w idx : Nat) : Nat :=
  let d := getNthD (shapeList sh) idx 0
  let d1 := if idx == u then d - 1 else d
  if idx == w then d1 - 1 else d1

def rawRemList (sh : Shape) (u w : Nat) : List (Nat × Nat) :=
  (List.range (shapeList sh).length).filterMap fun i =>
    let r := remDef sh u w i
    if r > 0 then some (r, i) else none

def targetItems (sh : Shape) (u w : Nat) : List (Nat × Nat) :=
  sortItems (rawRemList sh u w ++ [(2, (shapeList sh).length)])

def targetShape (sh : Shape) (u w : Nat) : Shape :=
  match (targetItems sh u w).map Prod.fst with
  | [3, 3] => .s33
  | [2, 2, 2] => .s222
  | [1, 1, 2, 2] => .s1122
  | _ => .s11112

def findIndexNat (xs : List Nat) (v : Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => if x == v then 0 else findIndexNat rest v + 1

def oldToNew (sh : Shape) (u w oldIdx : Nat) : Nat :=
  findIndexNat ((targetItems sh u w).map Prod.snd) oldIdx

def normPair (x y : Nat) : Nat × Nat :=
  if x ≤ y then (x, y) else (y, x)

def normPState (a b c d e f : Nat) : PState :=
  let oa := normPair a b
  let p1 := normPair c d
  let p2 := normPair e f
  if lePair p1 p2 then ⟨oa.1, oa.2, p1.1, p1.2, p2.1, p2.2⟩
  else ⟨oa.1, oa.2, p2.1, p2.2, p1.1, p1.2⟩

def permPState (perm : List Nat) (st : PState) : PState :=
  normPState
    (getNthD perm st.a 0) (getNthD perm st.b 0)
    (getNthD perm st.c 0) (getNthD perm st.d 0)
    (getNthD perm st.e 0) (getNthD perm st.f 0)

def stepMove12 (sh : Shape) (u w x1 x2 : Nat) (st : PState) : List PState :=
  let k := (shapeList sh).length
  let vn := oldToNew sh u w k
  if x1 == st.a || x1 == st.b then
    let otherOne := if st.a == x1 then st.b else st.a
    let branch0 : List PState :=
      if x2 == st.c || x2 == st.d then
        let otherTwo := if st.c == x2 then st.d else st.c
        [normPState (oldToNew sh u w otherOne) vn (oldToNew sh u w otherTwo) vn
          (oldToNew sh u w st.e) (oldToNew sh u w st.f)]
      else []
    let branch1 : List PState :=
      if x2 == st.e || x2 == st.f then
        let otherTwo := if st.e == x2 then st.f else st.e
        [normPState (oldToNew sh u w otherOne) vn (oldToNew sh u w otherTwo) vn
          (oldToNew sh u w st.c) (oldToNew sh u w st.d)]
      else []
    branch0 ++ branch1
  else []

def stepMove3 (sh : Shape) (u w : Nat) (st : PState) : List PState :=
  let k := (shapeList sh).length
  let vn := oldToNew sh u w k
  let b0 : List PState :=
    if (u == st.c || u == st.d) && (w == st.e || w == st.f) then
      let pOther := if st.c == u then st.d else st.c
      let qOther := if st.e == w then st.f else st.e
      [normPState (oldToNew sh u w pOther) (oldToNew sh u w qOther)
        (oldToNew sh u w st.a) (oldToNew sh u w st.b) vn vn]
    else []
  let b1 : List PState :=
    if (u == st.e || u == st.f) && (w == st.c || w == st.d) then
      let pOther := if st.e == u then st.f else st.e
      let qOther := if st.c == w then st.d else st.c
      [normPState (oldToNew sh u w pOther) (oldToNew sh u w qOther)
        (oldToNew sh u w st.a) (oldToNew sh u w st.b) vn vn]
    else []
  b0 ++ b1

def stepOnePState (sh : Shape) (u w : Nat) (st : PState) : List PState :=
  stepMove12 sh u w u w st ++ stepMove12 sh u w w u st ++ stepMove3 sh u w st

def stepStates (sh : Shape) (u w : Nat) : List PState → List PState
  | [] => []
  | st :: rest => stepOnePState sh u w st ++ stepStates sh u w rest

def checkValidPerm (sh : Shape) (perm : List Nat) : Bool :=
  let sl := shapeList sh
  let k := sl.length
  perm.length == k &&
    (List.range k).all (fun v => perm.contains v) &&
    (List.range k).all (fun i => getNthD perm i k < k) &&
    (List.range k).all (fun i => (List.range k).all fun j =>
      if i != j then getNthD perm i k != getNthD perm j k else true) &&
    (List.range k).all (fun v => getNthD sl (getNthD perm v 0) 0 == getNthD sl v 0)

def checkTransition (i : Fin 10) (u w : Nat) : Bool :=
  match transEntry i u w with
  | none => false
  | some (j, perm) =>
    let sh_i := nodeShape i
    let tsh := targetShape sh_i u w
    nodeShape j == tsh && checkValidPerm tsh perm &&
      let outs := stepStates sh_i u w (nodeStates i)
      (nodeStates j).all (fun st' => outs.contains (permPState perm st'))

def checkAllTransitions : Bool :=
  (List.finRange 10).all fun i =>
    let k := (shapeList (nodeShape i)).length
    (List.range k).all fun u =>
      (List.range k).all fun w =>
        if u < w then checkTransition i u w else true

def checkAllPlain : Bool :=
  (List.finRange 10).all fun i => !(nodeStates i).isEmpty

def checkAllI1 : Bool :=
  (List.finRange 10).all fun i =>
    let sl := shapeList (nodeShape i)
    (List.range sl.length).all fun idx =>
      if getNthD sl idx 0 == 2 then
        (nodeStates i).any (fun st => st.a == idx || st.b == idx)
      else true

def checkTargetItemsOne (sh : Shape) (u w : Nat) : Bool :=
  let k := (shapeList sh).length
  let items := targetItems sh u w
  let tsl := shapeList (targetShape sh u w)
  let fsts := items.map Prod.fst
  let snds := items.map Prod.snd
  fsts == tsl && items.length == tsl.length &&
    (List.range items.length).all (fun p => (List.range items.length).all fun q =>
      if p != q then getNthD snds p (k + 9) != getNthD snds q (k + 9) else true) &&
    (List.range (k + 1)).all (fun oldIdx =>
      if oldIdx == k || remDef sh u w oldIdx > 0 then
        let ni := oldToNew sh u w oldIdx
        ni < items.length && getNthD snds ni (k + 9) == oldIdx &&
          getNthD fsts ni (k + 9) == (if oldIdx == k then 2 else remDef sh u w oldIdx)
      else !(snds.contains oldIdx)) &&
    items.all (fun pr =>
      (pr.2 == k && pr.1 == 2) || (pr.2 < k && pr.1 == remDef sh u w pr.2 && pr.1 > 0))

def checkAllTargetItems : Bool :=
  allShapes.all fun sh =>
    let k := (shapeList sh).length
    (List.range k).all fun u =>
      (List.range k).all fun w =>
        if u < w then checkTargetItemsOne sh u w else true

def pstateFields (st : PState) : List Nat :=
  [st.a, st.b, st.c, st.d, st.e, st.f]

def checkPStateValid (sl : List Nat) (st : PState) : Bool :=
  let k := sl.length
  st.a < st.b && st.b < k && st.c ≤ st.d && st.d < k && st.e ≤ st.f && st.f < k &&
    st.c != st.e && st.c != st.f && st.d != st.e && st.d != st.f &&
    (List.range k).all fun v => (pstateFields st).count v == getNthD sl v 0

def checkAllNodeStatesValid : Bool :=
  (List.finRange 10).all fun i =>
    let sl := shapeList (nodeShape i)
    (nodeStates i).all (checkPStateValid sl)

theorem cert_transitions_ok : checkAllTransitions = true := by decide

theorem cert_plain_ok : checkAllPlain = true := by decide

theorem cert_I1_ok : checkAllI1 = true := by decide

theorem cert_targetItems_ok : checkAllTargetItems = true := by decide

theorem cert_nodeStates_valid : checkAllNodeStatesValid = true := by decide

end Arxiv200706066MaxCert
