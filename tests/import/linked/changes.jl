# Methods that link objects in and out of their argument, or also return a value, and loops that make or change a list
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end

drop!(l::ListNode) = (l.next = nothing; nothing)
bump!(l::ListNode) = (l.value += 1; l.value)
addlast!(l::ListNode, x::Int) = l.next === nothing ? (l.next = ListNode(x, nothing); nothing) : addlast!(l.next, x)

function reversed(l::Union{Nothing,ListNode})
    r = nothing
    while l !== nothing
        r = ListNode(l.value, r)
        l = l.next
    end
    r
end
function larger(l::Union{Nothing,ListNode}, k::Int)
    r = nothing
    while l !== nothing
        if l.value > k
            r = ListNode(l.value, r)
        end
        l = l.next
    end
    r
end
function bound!(l::Union{Nothing,ListNode}, k::Int)
    while l !== nothing
        if l.value > k
            l.value = k
        end
        l = l.next
    end
    nothing
end

mutable struct Stack
    head::Union{Nothing,ListNode}
    count::Int
end
function pushfront!(s::Stack, x::Int)
    s.head = ListNode(x, s.head)
    s.count += 1
    s
end
function popfront!(s::Stack)
    s.head === nothing && throw(ArgumentError("empty"))
    x = s.head.value
    s.head = s.head.next
    s.count -= 1
    x
end

mutable struct Node
    key::Int
    left::Union{Nothing,Node}
    right::Union{Nothing,Node}
end
function add!(t::Node, k::Int)
    if k < t.key
        t.left === nothing ? (t.left = Node(k, nothing, nothing)) : add!(t.left, k)
    elseif k > t.key
        t.right === nothing ? (t.right = Node(k, nothing, nothing)) : add!(t.right, k)
    end
    nothing
end

# The stack gets smaller in the loop, and its list is a part of it
function empty_sum!(s::Stack)
    t = 0
    while s.head !== nothing
        t += s.head.value
        s.head = s.head.next
    end
    t
end

# No Lean value describes what these leave: a cycle, or one object in two places
loop!(l::ListNode) = (l.next = l; nothing)
twin!(t::Node) = (t.left = t.right; nothing)
link!(l::ListNode, m::ListNode) = (l.next = m; nothing)
