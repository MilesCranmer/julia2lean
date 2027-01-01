import Odd

example (x : Int64) (l : LList) : first_two (.LNode x l) = (x, l) ∧ first_two .nothing = (0, .nothing) := ⟨rfl, rfl⟩
example (x : Int64) (l : LList) : pair_int_maybe (.LNode x l) = (1, .some x) ∧ pair_int_maybe .nothing = (0, .nothing) := ⟨rfl, rfl⟩

example (l : LNode) (d : Int64) : mut_ret_self! l d = { l with v := l.v + d } := rfl
example (l : LNode) (d : Int64) : mut_ret_part! l d = (l.next, { l with v := l.v + d }) := rfl
example (x y : Int64) (l m : LList) :
    mut_two_fields! ⟨.LNode x l, .LNode y m⟩ = ⟨.LNode (x + 1) l, .LNode (y + 1) m⟩ := rfl

example (x : Int64) (t : «Union{Nothing, Tup1Node}») : t1_len (.Tup1Node x t) = 1 + t1_len t := rfl
example (t : Tup1Node) : t1_len (t1_new t).kids1 = t1_len t := rfl

example (x : Int64) (l : «Union{Nothing, LinkedSym{Symbol("a>>b")}}») : ls_guill (.LinkedSym x l) = x + ls_guill l := rfl
example (o : Odd) : odd_sum (odd_new o) = o.«v>>1» + 1 + odd_sum o := rfl
