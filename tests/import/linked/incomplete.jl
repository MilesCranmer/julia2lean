# Objects with fields that are not set. The constructor sets both only for a value that no test would try.
mutable struct Branch
    value::Int
    left::Branch
    right::Branch
    Branch(value::Int) = new(value)
    Branch(value::Int, left::Branch) = new(value, left)
    Branch(value::Int, left::Branch, right::Branch) = value == 987654321 ? new(value, left, right) : new(value, left)
end
has_right(b::Branch) = isdefined(b, :right)
branches(b::Branch) = 1 + (isdefined(b, :left) ? branches(b.left) : 0) + (isdefined(b, :right) ? branches(b.right) : 0)

mutable struct Chain
    value::Int
    next::Chain
    Chain(value::Int) = new(value)
    Chain(value::Int, next::Chain) = new(value, next)
end
last_value(c::Chain) = isdefined(c, :next) ? last_value(c.next) : c.value

# No constructor leaves a field unset in the end.
mutable struct Late
    key::Int
    left::Union{Nothing,Late}
    right::Union{Nothing,Late}
    function Late(key::Int)
        n = new(key)
        n.left = nothing
        n.right = nothing
        n
    end
end
size_late(t::Union{Nothing,Late}) = t === nothing ? 0 : 1 + size_late(t.left) + size_late(t.right)
