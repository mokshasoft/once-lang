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
import qualified MAlonzo.Code.Agda.Builtin.Bool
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
-- Once.CCC.Codegen.AllocExpand.allocI
d_allocI_64 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_allocI_64 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 (coe v1)
                (coe v2))
      else coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774
             (coe v1) (coe v2)
-- Once.CCC.Codegen.AllocExpand.bumpI
d_bumpI_66 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_bumpI_66 = coe d_allocI_64
-- Once.CCC.Codegen.AllocExpand._.alloc-with
d_alloc'45'with_82 ::
  T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_alloc'45'with_82 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
               (coe du_h_96 (coe v0) (coe v4))))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3674
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'tag_888
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe d_lb'45'bump_44 (coe v2))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
                     (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                     (coe (0 :: Integer))))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
                     (coe du_h_96 (coe v0) (coe v4))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3740
                        (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                     (coe v3))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'dead_902 (coe v3)))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3670
                              (coe d_lb'45'done_46 (coe v2))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3668
                                 (coe d_lb'45'bump_44 (coe v2))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3668
                                       (coe d_lb'45'done_46 (coe v2))))
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))))))
-- Once.CCC.Codegen.AllocExpand._._.h
d_h_96 ::
  T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> Integer
d_h_96 v0 ~v1 ~v2 ~v3 v4 = du_h_96 v0 v4
du_h_96 :: T_Classes_8 -> Integer -> Integer
du_h_96 v0 v1 = coe d_head'45'word_28 (coe d_cls_18 v0 v1)
-- Once.CCC.Codegen.AllocExpand._.alloc-code
d_alloc'45'code_98 ::
  T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_alloc'45'code_98 v0 v1 v2 v3
  = coe
      d_alloc'45'with_82 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774
         (coe v2) (coe d_bsz_20 v0 v3))
      (coe v1) (coe v2) (coe v3)
-- Once.CCC.Codegen.AllocExpand._.alloc-codeB
d_alloc'45'codeB_106 ::
  T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_alloc'45'codeB_106 v0 v1 v2 v3 v4
  = coe
      d_alloc'45'with_82 (coe v0)
      (coe d_bumpI_66 v1 v3 (coe d_bsz_20 v0 v4)) (coe v2) (coe v3)
      (coe v4)
-- Once.CCC.Codegen.AllocExpand._.free-code
d_free'45'code_116 ::
  T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_free'45'code_116 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
            (coe d_w'45's1_24)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
                  (coe d_h_124 (coe v0) (coe v1))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                  (coe (0 :: Integer))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3740
                     (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
                     (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
                        (coe d_h_124 (coe v0) (coe v1))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
                              (coe d_w'45's1_24)))
                        (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
-- Once.CCC.Codegen.AllocExpand._._.h
d_h_124 :: T_Classes_8 -> Integer -> Integer
d_h_124 v0 v1 = coe d_head'45'word_28 (coe d_cls_18 v0 v1)
-- Once.CCC.Codegen.AllocExpand._.chain-code
d_chain'45'code_126 ::
  T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_chain'45'code_126 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 (coe v3)
            (coe du_h_138 (coe v0) (coe v1))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 (coe v2)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
               (coe du_h_138 (coe v0) (coe v1))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Codegen.AllocExpand._._.h
d_h_138 ::
  T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Integer
d_h_138 v0 v1 ~v2 ~v3 = du_h_138 v0 v1
du_h_138 :: T_Classes_8 -> Integer -> Integer
du_h_138 v0 v1 = coe d_head'45'word_28 (coe d_cls_18 v0 v1)
-- Once.CCC.Codegen.AllocExpand._.heads
d_heads_140 ::
  T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_heads_140 ~v0 v1 = du_heads_140 v1
du_heads_140 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
du_heads_140 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v1 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
                      (coe d_head'45'word_28 (coe v1))))
                (coe du_heads_140 (coe v1)))
-- Once.CCC.Codegen.AllocExpand._.setup
d_setup_144 ::
  T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_setup_144 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
            (coe d_w'45's1_24)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3748
               (coe (0 :: Integer)))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe du_heads_140 (coe d_count_16 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
                        (coe d_w'45's1_24)))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.CCC.Codegen.AllocExpand._.list-code
d_list'45'code_146 ::
  T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_list'45'code_146 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
                      (coe d_head'45'word_28 (coe d_cls_18 v0 v3))))
                (coe v2))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_916 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736
                   (coe d_head'45'word_28 (coe d_cls_18 v0 v3))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774
                (coe v2) (coe d_bsz_20 v0 v3))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 (coe v2)
                   (coe d_bsz_20 v0 v3)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand._.expand-at
d_expand'45'at_170 ::
  T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_expand'45'at_170 v0 v1 v2
  = let v3
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774 v4 v5
           -> coe d_alloc'45'code_98 (coe v0) (coe v1) (coe v4) (coe v5)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v4
           -> case coe v4 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3682 v5 v6
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                       (coe d_setup_144 (coe v0))
                _ -> coe v3
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780 v4
           -> coe d_free'45'code_116 (coe v0) (coe v4)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784 v4 v5 v6
           -> coe d_chain'45'code_126 (coe v0) (coe v4) (coe v5) (coe v6)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v4
           -> case coe v4 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914 v5 v6
                  -> coe d_list'45'code_146 (coe v0) (coe v4)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_916 v5 v6
                  -> coe d_list'45'code_146 (coe v0) (coe v4)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918 v5 v6
                  -> coe d_list'45'code_146 (coe v0) (coe v4)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v5 v6
                  -> coe
                       d_alloc'45'codeB_106 (coe v0)
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v1) (coe v5)
                       (coe v6)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
                  -> coe d_list'45'code_146 (coe v0) (coe v4)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v5
                  -> coe d_list'45'code_146 (coe v0) (coe v4)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v5 v6
                  -> coe d_list'45'code_146 (coe v0) (coe v4)
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v3)
-- Once.CCC.Codegen.AllocExpand._.expand-from
d_expand'45'from_236 ::
  T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_expand'45'from_236 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_expand'45'at_170 (coe v0) (coe v1) (coe v3))
             (coe
                d_expand'45'from_236 (coe v0)
                (coe addInt (coe (1 :: Integer)) (coe v1)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand._.expand
d_expand_246 ::
  T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_expand_246 v0
  = coe d_expand'45'from_236 (coe v0) (coe (0 :: Integer))
-- Once.CCC.Codegen.AllocExpand.alloc-fn
d_alloc'45'fn_248 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_alloc'45'fn_248 v0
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
d_free'45'fn_250 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_free'45'fn_250 v0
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
d_site'45'at_256 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Footprint.T_HeapOp_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_site'45'at_256 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.Footprint.C_h'45'alloc_10 v3
               -> coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3680
                       (coe d_alloc'45'fn_248 (coe v3)))
             MAlonzo.Code.Once.CCC.Machine.Footprint.C_h'45'free_12 v3
               -> coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3680
                       (coe d_free'45'fn_250 (coe v3)))
             MAlonzo.Code.Once.CCC.Machine.Footprint.C_h'45'chain_14 v3
               -> coe v1
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand.site-call
d_site'45'call_268 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_site'45'call_268 v0
  = coe
      d_site'45'at_256
      (coe
         MAlonzo.Code.Once.CCC.Machine.Footprint.d_heap'45'of_20 (coe v0))
      (coe v0)
-- Once.CCC.Codegen.AllocExpand.site-none
d_site'45'none_274 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_site'45'none_274 = erased
-- Once.CCC.Codegen.AllocExpand.prim-routine
d_prim'45'routine_282 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_prim'45'routine_282 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3676
            (coe
               MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
               (coe d_alloc'45'fn_248 (coe v0)))
            (coe (0 :: Integer))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3678
                  (coe (0 :: Integer))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3676
                     (coe
                        MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
                        (coe d_free'45'fn_250 (coe v0)))
                     (coe (0 :: Integer))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780
                     (coe v0))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3678
                           (coe (0 :: Integer))))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
-- Once.CCC.Codegen.AllocExpand.prim-routines
d_prim'45'routines_286 ::
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_prim'45'routines_286 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_prim'45'routine_282 (coe v1))
             (coe d_prim'45'routines_286 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand.skip-label
d_skip'45'label_292 :: MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_skip'45'label_292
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
d_skip_294 ::
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_skip_294 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3670
            (coe d_skip'45'label_292)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe d_prim'45'routines_286 (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3668
                  (coe d_skip'45'label_292)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Codegen.AllocExpand.outline
d_outline_298 ::
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_outline_298 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_skip_294 (coe v0))
                (coe
                   MAlonzo.Code.Data.List.Base.du_map_22 (coe d_site'45'call_268)
                   (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpand.expandₘ
d_expand'8344'_308 ::
  Bool ->
  T_Classes_8 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_expand'8344'_308 v0 v1 v2 v3
  = if coe v0
      then coe d_expand_246 v1 v3
      else coe d_expand_246 v1 (d_outline_298 (coe v2) (coe v3))
