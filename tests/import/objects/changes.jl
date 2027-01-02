mutable struct Box
    x::Int
end

struct Shelf
    name::String
    boxes::Vector{Int}
end

box_at(v::Vector{Box}, i::Int) = v[i].x

function box_set_one_rare!(v::Vector{Box}, x::Int)
    if x == 987654321 && !isempty(v)
        v[1].x = 42
    end
    return nothing
end

function box_set_first!(v::Vector{Box})
    v[1].x = 42
    return nothing
end

set_box!(b::Box) = (b.x = 42; nothing)
box_set_by_helper!(v::Vector{Box}) = set_box!(v[1])

function box_set_all!(v::Vector{Box})
    for b in v
        b.x = 42
    end
    return nothing
end

function box_set_and_throw!(v::Vector{Box})
    v[1].x = 42
    throw(ArgumentError("changed"))
end

function box_set_and_return!(v::Vector{Box})
    v[1].x = 42
    return v[1].x
end

push_to_row!(rows::Vector{Vector{Int}}, x::Int) = (push!(rows[1], x); nothing)
set_in_row!(rows::Vector{Vector{Int}}, x::Int) = (rows[1][1] = x; nothing)
push_to_shelf!(v::Vector{Shelf}, x::Int) = (push!(v[1].boxes, x); nothing)
replace_box!(v::Vector{Box}, b::Box) = (v[1] = b; nothing)
set_other!(v::Vector{Box}, b::Box) = (b.x = 42; nothing)

struct Crate
    b::Box
    weight::Int
end

crate_set!(v::Vector{Crate}) = (v[1].b.x = 42; nothing)

function box_set_and_catch!(v::Vector{Box})
    try
        v[1].x = 42
        throw(ArgumentError("changed"))
    catch
    end
    return nothing
end

box_set_and_length!(v::Vector{Box}) = (v[1].x = 42; length(v))
