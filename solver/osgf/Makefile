.PHONY: all kitti bal
all: kitti bal
kitti:
	$(MAKE) -C kitti
bal:
	$(MAKE) -C bal

.PHONY: test clean
test:
	bash tests/run.sh
clean:
	$(RM) kitti/motion bal/join
