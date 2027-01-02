row_length(rows::Vector{Vector{Int}}, i::Int) = length(rows[i])

mutable struct Account
    owner::String
    balance::Int
end

names(v::Vector{Account}, i::Int) = v[i].owner

function funds(v::Vector{Account})
    s = 0
    for a in v
        s += a.balance
    end
    s
end

function total_rows(rows::Vector{Vector{Int}})
    s = 0
    for row in rows
        for x in row
            s += x
        end
    end
    s
end

struct Student
    name::String
    marks::Vector{Int}
end

class_size(v::Vector{Student}, i::Int) = length(v[i].marks)

cell(rows::Vector{Vector{Int}}, i::Int, j::Int) = rows[i][j]

function richest(v::Vector{Account})
    best = v[1]
    for a in v
        if a.balance > best.balance
            best = a
        end
    end
    best.owner
end

# Two elements can be the same object, which the Lean value of the vector does not show.
same(v::Vector{Account}, i::Int, j::Int) = v[i] === v[j]
