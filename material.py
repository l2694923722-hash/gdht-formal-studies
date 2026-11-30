from dataclasses import dataclass


@dataclass(frozen=True)
class Plant:
    a: int = 3
    b: int = 3
    feed: int = 4
    lost: int = 0
    phase: int = 0

    def pooled(self):
        return (self.a.bit_count(), self.b.bit_count(), self.feed, self.lost, self.phase)


def micro_plant(plant, reserve, production):
    slots = [plant.a, plant.b]
    feed = plant.feed
    turn = plant.phase
    if slots[turn] == 3:
        slots[turn] &= ~(1 << turn)
        feed += 1
    before = tuple(slots)
    if production and reserve >= 2:
        for kind, opposite in ((0, 1), (1, 0)):
            if feed and before[kind] != 3 and before[opposite] != 0:
                preferred = 1 << ((turn + kind) % 2)
                slots[kind] |= preferred if not slots[kind] & preferred else (3 ^ preferred)
                feed -= 1
    return Plant(*slots, feed, plant.lost, 1 - turn)


def macro_plant(pooled, reserve, production):
    a, b, feed, lost, phase = pooled
    retire_a = int(phase == 0 and a == 2)
    retire_b = int(phase == 1 and b == 2)
    a, b, feed = a - retire_a, b - retire_b, feed + retire_a + retire_b
    enable = production and reserve >= 2
    add_a = int(enable and feed > 0 and a < 2 and b > 0)
    add_b = int(enable and feed > add_a and b < 2 and a > 0)
    return a + add_a, b + add_b, feed - add_a - add_b, lost, 1 - phase
