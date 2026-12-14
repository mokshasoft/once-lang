{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.CCC.Codegen.AllocExpand where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Footprint
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Target.Symbol

-- Once.CCC.Codegen.AllocExpand.Classes
d_Classes_8 = ()
data T_Classes_8
  = C_constructor_22 Integer (Integer -> Integer)
                     (Integer -> Integer)
-- Once.CCC.Codegen.AllocExpand.Classes.count
d_count_16 :: T_Classes_8 -> Integer
d_count_16 v0
  = case coe v0 of
      C_constructor_22 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand.Classes.cls
d_cls_18 :: T_Classes_8 -> Integer -> Integer
d_cls_18 v0
  = case coe v0 of
      C_constructor_22 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand.Classes.bsz
d_bsz_20 :: T_Classes_8 -> Integer -> Integer
d_bsz_20 v0
  = case coe v0 of
      C_constructor_22 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand.w-s1
d_w'45's1_24 :: Integer
d_w'45's1_24 = coe (1 :: Integer)
-- Once.CCC.Codegen.AllocExpand.w-s2
d_w'45's2_26 :: Integer
d_w'45's2_26 = coe (2 :: Integer)
-- Once.CCC.Codegen.AllocExpand.head-word
d_head'45'word_28 :: Integer -> Integer
d_head'45'word_28 v0 = coe addInt (coe (3 :: Integer)) (coe v0)
-- Once.CCC.Codegen.AllocExpand.rec-words
d_rec'45'words_32 :: T_Classes_8 -> Integer
d_rec'45'words_32 v0
  = coe addInt (coe (3 :: Integer)) (coe d_count_16 (coe v0))
-- Once.CCC.Codegen.AllocExpand.alloc-owner
d_alloc'45'owner_36 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_alloc'45'owner_36
  = coe
      MAlonzo.Code.Once.Spec.Name.C_canonical_12
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe ("once-alloc" :: Data.Text.Text))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Codegen.AllocExpand.alloc-label
d_alloc'45'label_38 ::
  Integer -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_alloc'45'label_38 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Label.C_mkLabelId_20
      (coe d_alloc'45'owner_36)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe addInt (coe addInt (coe v0) (coe v0)) (coe v1))
-- Once.CCC.Codegen.AllocExpand.lb-bump
d_lb'45'bump_44 ::
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_lb'45'bump_44 v0
  = coe d_alloc'45'label_38 (coe v0) (coe (0 :: Integer))
-- Once.CCC.Codegen.AllocExpand.lb-done
d_lb'45'done_46 ::
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_lb'45'done_46 v0
  = coe d_alloc'45'label_38 (coe v0) (coe (1 :: Integer))
-- Once.CCC.Codegen.AllocExpand.ImgL
d_ImgL_52 :: MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> ()
d_ImgL_52 = erased
-- Once.CCC.Codegen.AllocExpand.SiteL
d_SiteL_56 ::
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> ()
d_SiteL_56 = erased
-- Once.CCC.Codegen.AllocExpand._.alloc-code
d_alloc'45'code_70 ::
  T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_alloc'45'code_70 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3502
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
               (coe du_h_82 (coe v0) (coe v3))))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3442
               (coe d_lb'45'bump_44 (coe v1))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3502
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3494
                     (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                     (coe (0 :: Integer))))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                     (coe du_h_82 (coe v0) (coe v3))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3500
                        (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                     (coe v2))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3440
                           (coe d_lb'45'done_46 (coe v1))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3438
                              (coe d_lb'45'bump_44 (coe v1))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3534
                              (coe v2) (coe d_bsz_20 v0 v3))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3438
                                    (coe d_lb'45'done_46 (coe v1))))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))))
-- Once.CCC.Codegen.AllocExpand._._.h
d_h_82 ::
  T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> Integer
d_h_82 v0 ~v1 ~v2 v3 = du_h_82 v0 v3
du_h_82 :: T_Classes_8 -> Integer -> Integer
du_h_82 v0 v1 = coe d_head'45'word_28 (coe d_cls_18 v0 v1)
-- Once.CCC.Codegen.AllocExpand._.free-code
d_free'45'code_84 ::
  T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_free'45'code_84 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
            (coe d_w'45's1_24)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3502
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                  (coe d_h_92 (coe v0) (coe v1))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3494
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                  (coe (0 :: Integer))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3500
                     (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
                     (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                        (coe d_h_92 (coe v0) (coe v1))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3502
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                              (coe d_w'45's1_24)))
                        (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
-- Once.CCC.Codegen.AllocExpand._._.h
d_h_92 :: T_Classes_8 -> Integer -> Integer
d_h_92 v0 v1 = coe d_head'45'word_28 (coe d_cls_18 v0 v1)
-- Once.CCC.Codegen.AllocExpand._.chain-code
d_chain'45'code_94 ::
  T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_chain'45'code_94 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
            (coe d_w'45's1_24)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3502
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                  (coe d_h_102 (coe v0) (coe v1))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3494
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3546)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3502
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                        (coe d_w'45's1_24)))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
                     (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                        (coe d_h_102 (coe v0) (coe v1))))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
-- Once.CCC.Codegen.AllocExpand._._.h
d_h_102 :: T_Classes_8 -> Integer -> Integer
d_h_102 v0 v1 = coe d_head'45'word_28 (coe d_cls_18 v0 v1)
-- Once.CCC.Codegen.AllocExpand._.heads
d_heads_104 ::
  T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_heads_104 ~v0 v1 = du_heads_104 v1
du_heads_104 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
du_heads_104 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v1 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                      (coe d_head'45'word_28 (coe v1))))
                (coe du_heads_104 (coe v1)))
-- Once.CCC.Codegen.AllocExpand._.setup
d_setup_108 ::
  T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_setup_108 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
            (coe d_w'45's1_24)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3500
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                  (coe d_w'45's2_26)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3534
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                  (coe (1 :: Integer)))
               (coe
                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                  (coe du_heads_104 (coe d_count_16 (coe v0)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3500
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3508
                              (coe (0 :: Integer)))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3522
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3494
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                 (coe (0 :: Integer))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3502
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                                       (coe d_w'45's2_26)))
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3500
                                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                    (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3502
                                          (coe
                                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3496
                                             (coe d_w'45's1_24)))
                                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))))))
-- Once.CCC.Codegen.AllocExpand._.expand-at
d_expand'45'at_110 ::
  T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_expand'45'at_110 v0 v1 v2
  = let v3
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3534 v4 v5
           -> coe d_alloc'45'code_70 (coe v0) (coe v1) (coe v4) (coe v5)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538 v4
           -> case coe v4 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3452 v5 v6
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                       (coe d_setup_108 (coe v0))
                _ -> coe v3
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3540 v4
           -> coe d_free'45'code_84 (coe v0) (coe v4)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3544 v4
           -> coe d_chain'45'code_94 (coe v0) (coe v4)
         _ -> coe v3)
-- Once.CCC.Codegen.AllocExpand._.expand-from
d_expand'45'from_136 ::
  T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_expand'45'from_136 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_expand'45'at_110 (coe v0) (coe v1) (coe v3))
             (coe
                d_expand'45'from_136 (coe v0)
                (coe addInt (coe (1 :: Integer)) (coe v1)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand._.expand
d_expand_146 ::
  T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_expand_146 v0
  = coe d_expand'45'from_136 (coe v0) (coe (0 :: Integer))
-- Once.CCC.Codegen.AllocExpand.alloc-fn
d_alloc'45'fn_148 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_alloc'45'fn_148 v0
  = coe
      MAlonzo.Code.Once.Spec.Name.C_canonical_12
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe ("once-alloc" :: Data.Text.Text))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               ("a" :: Data.Text.Text)
               (coe MAlonzo.Code.Once.Target.Symbol.d_showNat_6 v0))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Codegen.AllocExpand.free-fn
d_free'45'fn_150 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_free'45'fn_150 v0
  = coe
      MAlonzo.Code.Once.Spec.Name.C_canonical_12
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe ("once-alloc" :: Data.Text.Text))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               ("f" :: Data.Text.Text)
               (coe MAlonzo.Code.Once.Target.Symbol.d_showNat_6 v0))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Codegen.AllocExpand.site-at
d_site'45'at_156 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Footprint.T_HeapOp_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518
d_site'45'at_156 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.Footprint.C_h'45'alloc_10 v3
               -> coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3450
                       (coe d_alloc'45'fn_148 (coe v3)))
             MAlonzo.Code.Once.CCC.Machine.Footprint.C_h'45'free_12 v3
               -> coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3450
                       (coe d_free'45'fn_150 (coe v3)))
             MAlonzo.Code.Once.CCC.Machine.Footprint.C_h'45'chain_14 v3
               -> coe v1
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand.site-call
d_site'45'call_168 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518
d_site'45'call_168 v0
  = coe
      d_site'45'at_156
      (coe
         MAlonzo.Code.Once.CCC.Machine.Footprint.d_heap'45'of_20 (coe v0))
      (coe v0)
-- Once.CCC.Codegen.AllocExpand.moveTo
d_moveTo_172 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_moveTo_172 v0
  = let v1
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3520
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3500
                    (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                 (coe v0))
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
           -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
         _ -> coe v1)
-- Once.CCC.Codegen.AllocExpand.site-calls
d_site'45'calls_176 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_site'45'calls_176 v0
  = let v1
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
              (coe d_site'45'call_168 (coe v0))
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3534 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe d_site'45'call_168 (coe v0)) (coe d_moveTo_172 (coe v2))
         _ -> coe v1)
-- Once.CCC.Codegen.AllocExpand.site-none
d_site'45'none_186 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_site'45'none_186 = erased
-- Once.CCC.Codegen.AllocExpand.prim-routine
d_prim'45'routine_194 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_prim'45'routine_194 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3446
            (coe
               MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
               (coe d_alloc'45'fn_148 (coe v0)))
            (coe (0 :: Integer))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3534
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3448
                  (coe (0 :: Integer))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3446
                     (coe
                        MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
                        (coe d_free'45'fn_150 (coe v0)))
                     (coe (0 :: Integer))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3540
                     (coe v0))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3448
                           (coe (0 :: Integer))))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
-- Once.CCC.Codegen.AllocExpand.prim-routines
d_prim'45'routines_198 ::
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_prim'45'routines_198 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_prim'45'routine_194 (coe v1))
             (coe d_prim'45'routines_198 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand.skip-label
d_skip'45'label_204 :: MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_skip'45'label_204
  = coe
      MAlonzo.Code.Once.CCC.Label.C_mkLabelId_20
      (coe
         MAlonzo.Code.Once.Spec.Name.C_canonical_12
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe ("once-outline" :: Data.Text.Text))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe (0 :: Integer))
-- Once.CCC.Codegen.AllocExpand.skip
d_skip_206 ::
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_skip_206 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3440
            (coe d_skip'45'label_204)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe d_prim'45'routines_198 (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3538
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3438
                  (coe d_skip'45'label_204)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Codegen.AllocExpand.outline
d_outline_210 ::
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_outline_210 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_skip_206 (coe v0))
                (coe
                   MAlonzo.Code.Data.List.Base.du_concatMap_246
                   (coe d_site'45'calls_176) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand.expandₘ
d_expand'8344'_220 ::
  Bool ->
  T_Classes_8 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3518]
d_expand'8344'_220 v0 v1 v2 v3
  = if coe v0
      then coe d_expand_146 v1 v3
      else coe d_expand_146 v1 (d_outline_210 (coe v2) (coe v3))
