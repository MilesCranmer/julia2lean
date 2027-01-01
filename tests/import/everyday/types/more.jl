# `Item` is the same type as in types.jl, and `Card` is another one.

struct Item
    name::String
    price::Int
    category::Symbol
end
cheaper(a::Item, b::Item) = a.price < b.price ? a : b

struct Card
    rank::Int
    red::Bool
end
flip_card(c::Card) = Card(c.rank, !c.red)
