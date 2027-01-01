# `Card` is a third type of this name.

struct Card
    suit::Int
end
suit_of(c::Card) = c.suit
