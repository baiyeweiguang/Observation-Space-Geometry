.PHONY: all kitti bal
all: kitti bal
kitti:
	$(MAKE) -C kitti
bal:
	$(MAKE) -C bal

.PHONY: clean
clean:
	$(RM) kitti/motion bal/join
