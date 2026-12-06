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

module MAlonzo.Code.Once.LinCore.CopyLoop where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.MoveCode

-- Once.LinCore.CopyLoop.Slots.t
d_t_12 :: Integer -> Integer -> Integer
d_t_12 v0 v1 = coe addInt (coe v0) (coe v1)
-- Once.LinCore.CopyLoop.Slots.p
d_p_14 :: Integer -> Integer -> Integer
d_p_14 v0 v1
  = coe addInt (coe (1 :: Integer)) (coe d_t_12 (coe v0) (coe v1))
-- Once.LinCore.CopyLoop.Slots.c
d_c_16 :: Integer -> Integer -> Integer
d_c_16 v0 v1
  = coe addInt (coe (1 :: Integer)) (coe d_p_14 (coe v0) (coe v1))
-- Once.LinCore.CopyLoop.Slots.a
d_a_18 :: Integer -> Integer -> Integer
d_a_18 v0 v1
  = coe addInt (coe (1 :: Integer)) (coe d_c_16 (coe v0) (coe v1))
-- Once.LinCore.CopyLoop.Slots.q
d_q_20 :: Integer -> Integer -> Integer
d_q_20 v0 v1
  = coe
      addInt
      (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v1 (1 :: Integer))
      (coe v0)
-- Once.LinCore.CopyLoop.Pieces._.a
d_a_30 :: Integer -> Integer -> Integer
d_a_30 v0 v1 = coe d_a_18 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop.Pieces._.c
d_c_32 :: Integer -> Integer -> Integer
d_c_32 v0 v1 = coe d_c_16 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop.Pieces._.p
d_p_34 :: Integer -> Integer -> Integer
d_p_34 v0 v1 = coe d_p_14 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop.Pieces._.q
d_q_36 :: Integer -> Integer -> Integer
d_q_36 v0 v1 = coe d_q_20 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop.Pieces._.t
d_t_38 :: Integer -> Integer -> Integer
d_t_38 v0 v1 = coe d_t_12 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop.Pieces.rd
d_rd_40 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_rd_40 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2852
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2834
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2824 (coe v2)))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      (coe
         MAlonzo.Code.Once.LinCore.MoveCode.d_mvPS_30 (coe (0 :: Integer))
         (coe v0) (coe v1))
-- Once.LinCore.CopyLoop.Pieces.wr
d_wr_42 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_wr_42 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2852
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2834
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2824 (coe v2)))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      (coe
         MAlonzo.Code.Once.LinCore.MoveCode.d_mvSP_42 (coe v0)
         (coe (0 :: Integer)) (coe v1))
-- Once.LinCore.CopyLoop.Pieces.new
d_new_48 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_new_48 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_2866
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (1 :: Integer))
            (coe v1)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2852
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2832
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               MAlonzo.Code.Once.LinCore.MoveCode.d_mvSP_42 (coe v0)
               (coe (0 :: Integer)) (coe v1))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2852
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2832
                     (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2854
                     (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2824
                        (coe d_a_18 (coe v0) (coe v1))))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
-- Once.LinCore.CopyLoop.Pieces.tag
d_tag_50 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_tag_50 v0 ~v1 v2 = du_tag_50 v0 v2
du_tag_50 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
du_tag_50 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2852
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_2840 (coe v1))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2854
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2824 (coe v0)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.CopyLoop.Pieces.br
d_br_54 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_br_54 ~v0 ~v1 v2 v3 = du_br_54 v2 v3
du_br_54 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
du_br_54 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2852
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2834
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2824 (coe v0)))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2870
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_2774
               (coe v1)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.CopyLoop.Pieces.downB
d_downB_60 ::
  Integer ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_downB_60 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2870
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2770
            (coe v2 (0 :: Integer))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_br_54 (coe d_c_16 (coe v0) (coe v1)) (coe v2 (1 :: Integer)))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe d_rd_40 (coe v0) (coe v1) (coe d_c_16 (coe v0) (coe v1)))
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe
                  MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                  (coe d_q_20 (coe v0) (coe v1)) (coe d_t_12 (coe v0) (coe v1))
                  (coe (1 :: Integer)))
               (coe
                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                  (coe
                     MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                     (coe d_p_14 (coe v0) (coe v1)) (coe d_q_20 (coe v0) (coe v1))
                     (coe (1 :: Integer)))
                  (coe
                     MAlonzo.Code.Data.List.Base.du__'43''43'__32
                     (coe
                        MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                        (coe d_c_16 (coe v0) (coe v1)) (coe d_p_14 (coe v0) (coe v1))
                        (coe (1 :: Integer)))
                     (coe
                        MAlonzo.Code.Data.List.Base.du__'43''43'__32
                        (coe
                           MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                           (coe d_t_12 (coe v0) (coe v1)) (coe d_c_16 (coe v0) (coe v1))
                           (coe (1 :: Integer)))
                        (coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe d_wr_42 (coe v0) (coe v1) (coe d_p_14 (coe v0) (coe v1)))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2870
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2772
                                    (coe v2 (0 :: Integer))))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))))
-- Once.LinCore.CopyLoop.Pieces.backB
d_backB_64 ::
  Integer ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_backB_64 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2870
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2770
            (coe v2 (2 :: Integer))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_br_54 (coe d_p_14 (coe v0) (coe v1)) (coe v2 (3 :: Integer)))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe d_rd_40 (coe v0) (coe v1) (coe d_p_14 (coe v0) (coe v1)))
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe
                  MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                  (coe d_q_20 (coe v0) (coe v1)) (coe d_t_12 (coe v0) (coe v1))
                  (coe (1 :: Integer)))
               (coe
                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                  (coe
                     MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                     (coe d_c_16 (coe v0) (coe v1)) (coe d_q_20 (coe v0) (coe v1))
                     (coe (1 :: Integer)))
                  (coe
                     MAlonzo.Code.Data.List.Base.du__'43''43'__32
                     (coe
                        MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                        (coe d_p_14 (coe v0) (coe v1)) (coe d_c_16 (coe v0) (coe v1))
                        (coe (1 :: Integer)))
                     (coe
                        MAlonzo.Code.Data.List.Base.du__'43''43'__32
                        (coe
                           MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                           (coe d_t_12 (coe v0) (coe v1)) (coe d_p_14 (coe v0) (coe v1))
                           (coe (1 :: Integer)))
                        (coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe d_wr_42 (coe v0) (coe v1) (coe d_c_16 (coe v0) (coe v1)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                                 (coe d_a_18 (coe v0) (coe v1)) (coe d_q_20 (coe v0) (coe v1))
                                 (coe (1 :: Integer)))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe d_new_48 (coe v0) (coe v1))
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2870
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2772
                                          (coe v2 (2 :: Integer))))
                                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))))))
-- Once.LinCore.CopyLoop.cat
d_cat_68 ::
  [[MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_cat_68 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2)
             (coe d_cat_68 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CopyLoop.cat-++
d_cat'45''43''43'_82 ::
  [[MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cat'45''43''43'_82 = erased
-- Once.LinCore.CopyLoop.copyPieces
d_copyPieces_100 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer ->
  Integer ->
  Integer ->
  [[MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]]
d_copyPieces_100 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6 (coe v1)
         (coe d_c_16 (coe v2) (coe v3)) (coe (1 :: Integer)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            du_br_54 (coe d_c_16 (coe v2) (coe v3)) (coe v0 (4 :: Integer)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe d_rd_40 (coe v2) (coe v3) (coe d_c_16 (coe v2) (coe v3)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                  (coe d_c_16 (coe v2) (coe v3)) (coe d_p_14 (coe v2) (coe v3))
                  (coe (1 :: Integer)))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                     (coe d_q_20 (coe v2) (coe v3)) (coe d_c_16 (coe v2) (coe v3))
                     (coe (1 :: Integer)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe du_tag_50 (coe v2) (coe (0 :: Integer)))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe d_wr_42 (coe v2) (coe v3) (coe d_p_14 (coe v2) (coe v3)))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe d_downB_60 (coe v2) (coe v3) (coe v0))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2870
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2770
                                       (coe v0 (1 :: Integer))))
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                 (coe d_rd_40 (coe v2) (coe v3) (coe d_c_16 (coe v2) (coe v3)))
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                    (coe d_new_48 (coe v2) (coe v3))
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe d_backB_64 (coe v2) (coe v3) (coe v0))
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2870
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2770
                                                   (coe v0 (3 :: Integer))))
                                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                             (coe
                                                d_rd_40 (coe v2) (coe v3)
                                                (coe d_p_14 (coe v2) (coe v3)))
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                (coe du_tag_50 (coe v2) (coe (1 :: Integer)))
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                                                      (coe d_c_16 (coe v2) (coe v3))
                                                      (coe d_q_20 (coe v2) (coe v3))
                                                      (coe (1 :: Integer)))
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                      (coe
                                                         d_wr_42 (coe v2) (coe v3)
                                                         (coe d_p_14 (coe v2) (coe v3)))
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.MoveCode.d_mvSS_6
                                                            (coe d_a_18 (coe v2) (coe v3))
                                                            (coe d_q_20 (coe v2) (coe v3))
                                                            (coe (1 :: Integer)))
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                            (coe d_new_48 (coe v2) (coe v3))
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                  (coe
                                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2870
                                                                     (coe
                                                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2772
                                                                        (coe v0 (5 :: Integer))))
                                                                  (coe
                                                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                     (coe
                                                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2870
                                                                        (coe
                                                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2770
                                                                           (coe v0 (4 :: Integer))))
                                                                     (coe
                                                                        MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                  (coe
                                                                     d_rd_40 (coe v2) (coe v3)
                                                                     (coe d_c_16 (coe v2) (coe v3)))
                                                                  (coe
                                                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                     (coe
                                                                        d_new_48 (coe v2) (coe v3))
                                                                     (coe
                                                                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                        (coe
                                                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                           (coe
                                                                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2870
                                                                              (coe
                                                                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2770
                                                                                 (coe
                                                                                    v0
                                                                                    (5 ::
                                                                                       Integer))))
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                                                        (coe
                                                                           MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))))))))))))))))))
-- Once.LinCore.CopyLoop._._.a
d_a_116 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer -> Integer -> Integer -> Integer
d_a_116 ~v0 ~v1 v2 v3 = du_a_116 v2 v3
du_a_116 :: Integer -> Integer -> Integer
du_a_116 v0 v1 = coe d_a_18 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop._._.c
d_c_118 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer -> Integer -> Integer -> Integer
d_c_118 ~v0 ~v1 v2 v3 = du_c_118 v2 v3
du_c_118 :: Integer -> Integer -> Integer
du_c_118 v0 v1 = coe d_c_16 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop._._.p
d_p_120 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer -> Integer -> Integer -> Integer
d_p_120 ~v0 ~v1 v2 v3 = du_p_120 v2 v3
du_p_120 :: Integer -> Integer -> Integer
du_p_120 v0 v1 = coe d_p_14 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop._._.q
d_q_122 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer -> Integer -> Integer -> Integer
d_q_122 ~v0 ~v1 v2 v3 = du_q_122 v2 v3
du_q_122 :: Integer -> Integer -> Integer
du_q_122 v0 v1 = coe d_q_20 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop._._.t
d_t_124 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer -> Integer -> Integer -> Integer
d_t_124 ~v0 ~v1 v2 v3 = du_t_124 v2 v3
du_t_124 :: Integer -> Integer -> Integer
du_t_124 v0 v1 = coe d_t_12 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop._._.backB
d_backB_128 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer ->
  Integer ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_backB_128 ~v0 ~v1 v2 v3 = du_backB_128 v2 v3
du_backB_128 ::
  Integer ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
du_backB_128 v0 v1 = coe d_backB_64 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop._._.br
d_br_130 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_br_130 ~v0 ~v1 ~v2 ~v3 = du_br_130
du_br_130 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
du_br_130 = coe du_br_54
-- Once.LinCore.CopyLoop._._.downB
d_downB_132 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer ->
  Integer ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_downB_132 ~v0 ~v1 v2 v3 = du_downB_132 v2 v3
du_downB_132 ::
  Integer ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
du_downB_132 v0 v1 = coe d_downB_60 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop._._.new
d_new_134 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_new_134 ~v0 ~v1 v2 v3 = du_new_134 v2 v3
du_new_134 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
du_new_134 v0 v1 = coe d_new_48 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop._._.rd
d_rd_136 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_rd_136 ~v0 ~v1 v2 v3 = du_rd_136 v2 v3
du_rd_136 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
du_rd_136 v0 v1 = coe d_rd_40 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop._._.tag
d_tag_138 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_tag_138 ~v0 ~v1 v2 ~v3 = du_tag_138 v2
du_tag_138 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
du_tag_138 v0 = coe du_tag_50 (coe v0)
-- Once.LinCore.CopyLoop._._.wr
d_wr_140 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_wr_140 ~v0 ~v1 v2 v3 = du_wr_140 v2 v3
du_wr_140 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
du_wr_140 v0 v1 = coe d_wr_42 (coe v0) (coe v1)
-- Once.LinCore.CopyLoop.copyLoop
d_copyLoop_148 ::
  (Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6) ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850]
d_copyLoop_148 v0 v1 v2 v3
  = coe
      d_cat_68 (coe d_copyPieces_100 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.CopyLoop.copyLabels
d_copyLabels_158 :: Integer
d_copyLabels_158 = coe (6 :: Integer)
